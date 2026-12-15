-- Prove2me | Theorems.hex_79.hex_b2.Thm_SimpleOmega94_local_conc_step12b
-- name    : SimpleOmega94.local_conc_step12b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:02:31.361121+00:00
-- url     : https://prove2.me/theorems/79b2063f-be9d-5726-b19d-888cb1bc400d
-- title:
--   Local Arity Concentration Step 12b: Bundled Adjacency, Seam Energy Bound, Sum-Product Extension, and Chunk Pfaffian Lift
-- statement:
--   We establish four combinatorial and algebraic transformation engines required in Step 12 of the proof of Lemma 7.5 (local arity concentration):
--
--   1. **Bundled internal-edge host adjacency:** In a vertex-bundled network embedded into a $2$-distance-colored host graph $\Gamma$ with canonical bundle port orderings and at most two endpoints per internal wire, if two ports $(v_1, p_1)$ and $(v_2, p_2)$ share an internal wire $e$, then their host cells satisfy either $\mathrm{host}(v_1) = \mathrm{host}(v_2)$ or $\mathrm{adj}(\mathrm{host}(v_1), \mathrm{host}(v_2)) = \mathrm{true}$.
--
--   2. **Global seam-energy sum bound:** If every host cell holds at most $100 D$ vertices and the total vertex energy obeys
--      $$T \sum_{v} 8 R \Bigl(\sum_{u} \lfloor w'(v, u) / R \rfloor\Bigr)^2 \le 65 W H_{\mathrm{en}},$$
--      then summing over all oriented host seams $e = (h_1, h_2)$ ($h_1 < h_2$, $\mathrm{adj}(h_1, h_2)$) with seam charge $q_{\mathrm{seam}}(e) = \sum_{\mathrm{host}(v)=h_1} \sum_{\mathrm{host}(u)=h_2} \lfloor w'(v, u) / R \rfloor$ yields
--      $$T \sum_{e} 8 R \, q_{\mathrm{seam}}(e)^2 \le 17688 \, D W \cdot (2 H_{\mathrm{en}}).$$
--
--   3. **Occupied-cell sum–product extension:** For any commutative ring $K$, subset of occupied cells $\mathrm{Occ} = \{h : \mathrm{occ}(h) = \mathrm{true}\}$, and per-cell decompositions of $\mathrm{lhsCell}(a, b, h)$ into quadruple sums gated by predicates $P_1, P_2$ (with singleton dummy predicates $Q_1, \dots, Q_4$ on unoccupied cells), the product over occupied cells expands cleanly into a global quadruple sum over cell-indexed configurations $(c_1, c_2, c_3, c_4)$ with the inner sum over $(a, b)$ pushed inside.
--
--   4. **Single-cell chunk Pfaffian lift:** For any field $K$, chunk parameters $M_{\mathrm{ch}}, R_{\mathrm{blk}}, b, P$ ($R = R_{\mathrm{blk}} M_{\mathrm{ch}} b$), evaluation points $\mathrm{pts} : \mathrm{Fin}(s_{\mathrm{cell}} + \nu + K_{\mathrm{exp}}) \to K$, and selector padding from width $\mathrm{selW} \le \mathrm{selW}_{\max}$, the product over $j \in \mathrm{Fin}\,M_{\mathrm{ch}}$ of chunk-local Pfaffian contractions on layers $(z_P, \xi_P)$, $(z_b, \xi_b)$, and $\xi$ equals the global unchunked contraction over `Fin R` and `Fin (2 * R')` embedded into the extended site set $\mathrm{Fin}(s_{\mathrm{cell}} + \nu + K_{\mathrm{exp}})$ with empty partitions on the unused sites.
--
--   These four engines isolate the graph-theoretic, Cauchy–Schwarz, sum-interchange, and Pfaffian-reindexing manipulations needed to lift the Step-10 local network representation into the Step-12 three-layer planted state.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 12b (Graph adjacency, seam energy sum, sum/product extension, and chunk Pfaffian lift):**
Standalone fast-verifying helper module exporting 4 core engines used by `local_conc_step12`:
- **(12b.1)** Bundled internal-edge host adjacency (`bundled_internal_edge_adj`).
- **(12b.2)** Global seam-energy sum bound (`seam_energy_sum_bound`).
- **(12b.3)** Occupied-cell sum/product extension (`sum_prod_occ_extend_12d`).
- **(12b.4)** Single-cell chunk Pfaffian lift (`cell_chunk_lift_12d`). -/
theorem local_conc_step12b :
    -- (12b.1) Bundled internal-edge adjacency
    (∀ {D numHost numCols nExt numVerts numIntEdges : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (col : Fin numHost → Fin numCols)
    (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
    (hInt : ∀ e : Fin numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D))
    (extDeg : Fin numVerts → ℕ)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (_hInjLoc : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (_hCol2 : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (_hAdjSym : ∀ u v, adj u v = adj v u)
    (_hBwSelf : ∀ u, inBundleW u u = 0)
    (_hBwAdj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (_hDeg : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (_hExtPort : ∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b)
    (_hCanon : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
      ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            inBundleW u v') + j ∧
        wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e),
      ∀ v₁ p₁ v₂ p₂ e,
      wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
      hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
    -- (12b.2) Global seam energy sum bound
    (∀ {D W R T H_en numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (hostOf : Fin numVerts → Fin numHost)
    (inBundleW' : Fin numVerts → Fin numVerts → ℕ)
    (hVertsCell : ∀ h : Fin numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D)
    (hVertEn : T * (∑ v : Fin numVerts, 8 * R * (∑ u : Fin numVerts, inBundleW' v u / R) ^ 2) ≤
      65 * W * H_en),
      let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    T * (∑ e : SeamIdx, 8 * R * (qSeam' e) ^ 2) ≤ 17688 * D * W * (2 * H_en)) ∧
    -- (12b.3) Occupied-cell sum/product extension
    (∀ {K : Type} [CommRing K]
    {numHost : ℕ} {α β γ₁ γ₂ γ₃ γ₄ : Type}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃] [Fintype γ₄]
    (occ : Fin numHost → Bool)
    (P₁ : Fin numHost → γ₁ → Prop) (P₂ : Fin numHost → γ₁ → γ₂ → γ₃ → γ₄ → Prop)
    (z₁ : γ₁) (z₂ : γ₂) (z₃ : γ₃) (z₄ : γ₄)
    (Q₁ : γ₁ → Prop) (Q₂ : γ₂ → Prop) (Q₃ : γ₃ → Prop) (Q₄ : γ₄ → Prop)
    (_hQ₁ : ∀ x, Q₁ x ↔ x = z₁) (_hQ₂ : ∀ x, Q₂ x ↔ x = z₂)
    (_hQ₃ : ∀ x, Q₃ x ↔ x = z₃) (_hQ₄ : ∀ x, Q₄ x ↔ x = z₄)
    (bulk : β → K) (lhsCell : α → β → Fin numHost → K)
    (rhsCell : α → β → Fin numHost → γ₁ → γ₂ → γ₃ → γ₄ → K)
    (_hEq : ∀ a b h, occ h = true →
      lhsCell a b h =
        ∑ c₁ : γ₁, ∑ c₂ : γ₂, ∑ c₃ : γ₃, ∑ c₄ : γ₄,
          if P₁ h c₁ ∧ P₂ h c₁ c₂ c₃ c₄ then rhsCell a b h c₁ c₂ c₃ c₄ else 0),
      (∑ b : β, bulk b * ∑ a : α, ∏ h ∈ Finset.univ.filter (fun h => occ h = true), lhsCell a b h) =
    ∑ c₁ : Fin numHost → γ₁, ∑ c₂ : Fin numHost → γ₂,
      ∑ c₃ : Fin numHost → γ₃, ∑ c₄ : Fin numHost → γ₄,
        if (∀ h : Fin numHost,
              if occ h = true then P₁ h (c₁ h) ∧ P₂ h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
              else Q₁ (c₁ h) ∧ Q₂ (c₂ h) ∧ Q₃ (c₃ h) ∧ Q₄ (c₄ h)) then
          ∑ a : α, ∑ b : β, bulk b *
            ∏ h ∈ Finset.univ.filter (fun h => occ h = true),
              rhsCell a b h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
        else 0) ∧
    -- (12b.4) Single-cell chunk Pfaffian lift
    (∀ {K : Type} [Field K]
    {s_cell ν K_exp M_ch R_blk b P N_max_br N_gen M_B_max E_B_tot_cap selW selW_max : ℕ}
    (hν : 1 < ν) (hRblk : 1 ≤ R_blk) (hb : 1 ≤ b) (hselW : selW ≤ selW_max)
    (pts : Fin (s_cell + ν + K_exp) → K)
    (pt :
      ∀ (_hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
        (_s_br : (Fin ν → Fin (b + 1)) → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1))
        (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν),
        (Fin selW → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 →
        StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K)
    (cpt :
      ∀ (_hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
        (_s_br : (Fin ν → Fin (b + 1)) → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1))
        (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν),
        (Fin selW_max → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 →
        StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K)
    (_hcpt : ∀ hist s_br EA EB κ sel FA FB,
      cpt hist s_br EA EB κ sel FA FB =
        (if κ.1 = 0 then (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then (1 : K) else 0) else 1) *
        pt hist s_br EA EB κ (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hselW⟩) FA FB)
    (I_A : Fin (R_blk * M_ch * b) → Fin s_cell → Finset ℕ),
      let R' := R_blk * M_ch
    let R := R' * b
    let BType := Fin ν → Fin (b + 1)
    let z_P : Fin s_cell → K := fun i => (pts ⟨i.1, by omega⟩) ^ P
    let ξ_P : Fin ν → K := fun κ => (pts ⟨s_cell + κ.1, by omega⟩) ^ P
    let z_b : Fin s_cell → K := fun i => (pts ⟨i.1, by omega⟩) ^ b
    let ξ_b : Fin ν → K := fun κ => (pts ⟨s_cell + κ.1, by omega⟩) ^ b
    let ξ : Fin ν → K := fun κ => pts ⟨s_cell + κ.1, by omega⟩
    (∑ hist_h : Fin M_ch → BType → Fin (R_blk + 1),
      if ∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk then
        ∑ s_br_h : Fin M_ch → BType → Fin N_max_br,
          ∑ E_A_h : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
            ∑ E_B_h : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
              if (∀ j : Fin M_ch,
                    (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
                    (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
                    (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)) then
                ∏ j : Fin M_ch,
                  ∑ sel : Fin selW → Bool,
                    ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
                      ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                        if ∀ (κ : Fin ν) (r : Fin R_blk),
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                          (∏ κ : Fin ν, pt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ sel (F_A κ) (F_B κ)) *
                          (∏ sp : Fin (R_blk * b),
                            let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                              have hj := j.2; have hsp := sp.2
                              have hR : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
                              rw [hR]
                              calc j.1 * (R_blk * b) + sp.1 < j.1 * (R_blk * b) + R_blk * b := by omega
                                _ = (j.1 + 1) * (R_blk * b) := by ring
                                _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                              (cauchyVerts
                                (m := Fin.append
                                  (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append
                                    (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun i => ⟨I_A spFull i, by simp⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp : Fin (R_blk * b),
                            pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                              (cauchyVerts
                                (m := Fin.append (fun _ => 0)
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun _ => ⟨∅, by simp⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp' : Fin (2 * R_blk),
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts
                                (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                        else 0
              else 0
      else 0) =
    ∑ hist_h : Fin M_ch → BType → Fin (R_blk + 1),
      ∑ s_br_h : Fin M_ch → BType → Fin N_max_br,
        ∑ E_A_h : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
          ∑ E_B_h : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
            if (∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk) ∧
               (∀ j : Fin M_ch,
                 (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
                 (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
                 (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)) then
              ∑ sel : Fin M_ch → Fin selW_max → Bool,
                ∑ F_A : ∀ j : Fin M_ch, ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
                  ∑ F_B : ∀ j : Fin M_ch, ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                    if ∀ (j : Fin M_ch) (κ : Fin ν) (r : Fin R_blk),
                          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1, by omega⟩, (2 * m + 1)) % 2 =
                          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * m + 1)) % 2 then
                      let toCh (sp : Fin R) : Fin M_ch × Fin (R_blk * b) :=
                        (⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                            (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩,
                         ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
                      let toChB (sp' : Fin (2 * R')) : Fin M_ch × Fin (2 * R_blk) :=
                        (⟨sp'.1 / (2 * R_blk), Nat.div_lt_of_lt_mul
                            (lt_of_lt_of_eq sp'.2 (by dsimp only [R']; ring))⟩,
                         ⟨sp'.1 % (2 * R_blk), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
                      (∏ j : Fin M_ch, ∏ κ : Fin ν,
                        cpt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ (sel j) (F_A j κ) (F_B j κ)) *
                      (∏ sp : Fin R,
                        let spSite : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : w.1 < s_cell then I_A sp ⟨w.1, hw⟩
                          else if hw3 : w.1 < s_cell + ν then
                            let p := toCh sp
                            (F_A p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry (fun w => (pts w) ^ P))
                          (cauchyVerts (m := fun w => ∑ m ∈ spSite w, (2 * m + 1))
                            (fun w => ⟨spSite w, rfl⟩))) *
                      (∏ sp : Fin R,
                        let spSiteO : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                            let p := toCh sp
                            (F_A p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry (fun w => (pts w) ^ b))
                          (cauchyVerts (m := fun w => ∑ m ∈ spSiteO w, (2 * m + 1))
                            (fun w => ⟨spSiteO w, rfl⟩))) *
                      (∏ sp' : Fin (2 * R'),
                        let spSiteB : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                            let p := toChB sp'
                            (F_B p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry pts)
                          (cauchyVerts (m := fun w => ∑ m ∈ spSiteB w, (2 * m + 1))
                            (fun w => ⟨spSiteB w, rfl⟩)))
                    else 0
            else 0) := by
  sorry

end SimpleOmega94
