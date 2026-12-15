-- Prove2me | Theorems.hex_b5.hex_7a.Thm_SimpleOmega94_local_conc_step12c
-- name    : SimpleOmega94.local_conc_step12c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:03:32.617398+00:00
-- url     : https://prove2.me/theorems/b57aa206-4343-57fa-baee-b5f19739c9de
-- title:
--   Local Arity Concentration Step 12c: Occupied-Unoccupied Cell Split and Inner Seam Factorization
-- statement:
--   We establish two algebraic factorization identities connecting the Step-10 host-graph tensor network representation to the Step-12 three-layer Cauchy–Pfaffian expansion in the proof of Lemma 7.5 (local arity concentration):
--
--   1. **Occupied–unoccupied cell split (Step 6 / Step 10a):** Suppose a host-graph network has rounded bundle widths $w'(u, v) = \lceil w(u, v) / R \rceil R$ (leaving no remainder edges, so $\mathrm{RemIdx}$ is empty), local vertex bulk tensors $\mathrm{locVertBulk}$, and local cell forms $\mathrm{locForm}$ that evaluate to a constant product $\prod_{h \in \mathrm{Occ}} g_{\mathrm{occ}}(\mathrm{col}(h), \mathrm{nbrPres}(h), \mathrm{nbrOcc}(h))^R$ over the unoccupied host cells $h \notin \mathrm{Occ}$ (where every local slot has width $0$ and empty strict partition). Then the full contraction over all seam and vertex strict-partition assignments $(I_{\mathrm{seam}}, I_{\mathrm{vert}})$ factors out the unoccupied-cell constant and reduces the cell product strictly to the occupied cells $h \in \mathrm{Occ}$:
--      $$\sum_{I_{\mathrm{seam}}, I_{\mathrm{vert}}} \Bigl(\prod_v \mathrm{locVertBulk}_v\Bigr) \Bigl(\prod_{h} \prod_{sp < R} \mathrm{locForm}_h\Bigr) = \Bigl(\prod_{h \in \mathrm{Occ}} g_{\mathrm{occ}}(h)^R\Bigr) \sum_{I_{\mathrm{vert}}} \Bigl(\prod_v \mathrm{locVertBulk}_v\Bigr) \sum_{I_{\mathrm{seam}}} \prod_{h \in \mathrm{Occ}} \prod_{sp < R} \mathrm{locForm}_h.$$
--
--   2. **Inner seam-factorization identity (Step 10b):** Given occupied-cell local forms $L_{\mathrm{occ}}(h, \cdot)$ whose values on all bounded-cardinality strict-partition tuples are represented as linear combinations $\sum_{T \subseteq \mathrm{Fin}\,\nu} \alpha_{\mathrm{cell}}(h, T) \operatorname{Pf}\!\bigl(C(z_P \Vert \xi_P)|_{T \cup I}\bigr)$ (with a matching representation $\alpha_{\mathrm{zero}}$ for the zero-partition indicator), the inner contraction over fixed-weight per-slice seam partitions $I_{\mathrm{seam}}(e, sp) \in \mathrm{StrictPart}(8 q_{\mathrm{seam}}(e)^2)$ equals the contraction over total-weight multi-slice seam partitions $a_{\mathrm{seam}}(e) \in \mathrm{StrictPartPow}(R, 8 R q_{\mathrm{seam}}(e)^2)$:
--      $$\sum_{I_{\mathrm{seam}}} \prod_{h \in \mathrm{Occ}} \prod_{sp < R} L_{\mathrm{occ}}\bigl(h, \mathrm{ctFun}(I_{\mathrm{seam}}, h, sp)\bigr) = \sum_{a_{\mathrm{seam}}} \prod_{h \in \mathrm{Occ}} \prod_{sp < R} \sum_{T \subseteq \mathrm{Fin}\,\nu} \alpha_{\mathrm{cell}}(h, T)\,\operatorname{Pf}\!\bigl(C(z_P \Vert \xi_P)|_{T \cup I(h, sp; a_{\mathrm{seam}})}\bigr).$$
--
--   These two identities cleanly separate the unoccupied host background and lift fixed-slice seam sums to energy-conserving multi-slice `StrictPartPow` sums for the Step-12 cascade.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 12c (Step-6/10a occupied split and Step-10b inner factorization):**
Standalone fast-verifying helper module exporting two core engines used by `local_conc_step12`:
- **(12c.1)** Step-6/Step-10a occupied-unoccupied split (`part12d_step6_split`).
- **(12c.2)** Step-10b inner seam-factorization identity (`part12d_step10b_inner`). -/
theorem local_conc_step12c :
    -- (12c.1) Step-6/Step-10a occupied-unoccupied split
    (∀ {K : Type} [Field K]
    {D g R numHost numCols nExt numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (col : Fin numHost → Fin numCols)
    (deg' extDeg : Fin numVerts → ℕ)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (tables' : ∀ v : Fin numVerts, (Fin (deg' v) → Bool) → K)
    (x : Fin nExt → Bool)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (8 * q ^ 2))
    (locQ : Fin numCols → (Fin numCols → Bool) →
      (Fin (100 * D) → Bool) → (Fin (100 * D) → Bool) →
      (Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) → Fin (1 + 100 * D + g) → ℕ)
    (locForm :
      ∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
        (vPres vAnc : Fin (100 * D) → Bool)
        (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ),
        (∀ s : Fin (1 + 100 * D + g),
          StrictPart (8 * (locQ myCol nbrPres vPres vAnc Q_loc s) ^ 2)) → K)
    (locVertBulk :
      ∀ (myDeg myExtDeg : ℕ) (myBW : Fin numCols → Fin (100 * D) → ℕ),
        ((Fin myDeg → Bool) → K) → (Fin myExtDeg → Bool) →
        (Fin (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R) → Bool) →
        (Fin R → StrictPart (8 * (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R) ^ 2)) → K)
    (gOcc : Fin numCols → (Fin numCols → Bool) → (Fin numCols → Bool) → K),
      let nbrOf (h : Fin numHost) (c' : Fin numCols) : Option (Fin numHost) :=
      @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c')
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
      @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let nbrPres (h : Fin numHost) (c' : Fin numCols) : Bool := (nbrOf h c').isSome
    let vPres (h : Fin numHost) (i : Fin (100 * D)) : Bool := (vertAt h i).isSome
    let vAnc (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
      match vertAt h i with | none => false | some v => isAnchor v
    let occ (h : Fin numHost) : Bool := decide (∃ i : Fin (100 * D), vPres h i = true)
    let nbrOcc (h : Fin numHost) (c' : Fin numCols) : Bool :=
      match nbrOf h c' with | none => false | some h' => occ h'
    let inBundleW' (u v : Fin numVerts) : ℕ := ((inBundleW u v + R - 1) / R) * R
    let bwLoc (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      match nbrOf (hostOf v) c' with
      | none => 0
      | some h' => match vertAt h' j with
        | none => 0
        | some u => inBundleW v u
    let bwLoc' (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      ((bwLoc v c' j + R - 1) / R) * R
    let Q_loc (h : Fin numHost) (i : Fin (100 * D)) (c' : Fin numCols)
        (j : Fin (100 * D)) : ℕ :=
      match vertAt h i with
      | none => 0
      | some v => bwLoc' v c' j / R
    let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    let Occ := Finset.univ.filter (fun h : Fin numHost => occ h = true)
    let RemIdx := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
      Fin (inBundleW' p.1.1 p.1.2 % R)
    ∀ (vRemEdge : ∀ v : Fin numVerts, Fin (∑ c', ∑ j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) % R) → RemIdx)
      (hRemEmpty : IsEmpty RemIdx)
      (cellTuple :
        (∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2)) →
        (∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
          (match nbrOf (hostOf v) c' with
           | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
           | none => 0) / R) ^ 2)) →
        ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin (1 + 100 * D + g)),
          StrictPart (8 * (locQ (col h) (nbrPres h) (vPres h) (vAnc h)
            (fun i c' j => match vertAt h i with
              | some v => (match nbrOf (hostOf v) c' with
                  | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                  | none => 0) / R
              | none => 0) s) ^ 2))
      (hbwLoc'_eq : ∀ v c' j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) = bwLoc' v c' j)
      (hqV_eq : ∀ v, qV' v = ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j / R)
      (hQloc_eq : ∀ h,
        (fun i c' j => match vertAt h i with
          | some v => (match nbrOf (hostOf v) c' with
              | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
              | none => 0) / R
          | none => 0) = Q_loc h)
      (hUnocc_locQ0 : ∀ h s,
        locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0)
      (_hUnocc_data : ∀ h, occ h = false →
        vPres h = (fun _ => false) ∧ vAnc h = (fun _ => false) ∧ Q_loc h = (fun _ _ _ => 0))
      (_hStep10a_eq :
        (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
          (locForm (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
            (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
              rw [hUnocc_locQ0 h s]; exact (encOfQ 0 Fin.elim0).2⟩)) ^ R) =
        ∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R),
      (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
        ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
            (match nbrOf (hostOf v) c' with
             | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
             | none => 0) / R) ^ 2),
          (∏ v : Fin numVerts,
            locVertBulk (deg' v) (extDeg v)
              (fun c' j => match nbrOf (hostOf v) c' with
                | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                | none => 0)
              (tables' v) (fun p => x (vExtBit v p))
              (fun q => IsEmpty.elim hRemEmpty (vRemEdge v q)) (I_vert v)) *
          (∏ h : Fin numHost, ∏ sp : Fin R,
            locForm (col h) (nbrPres h) (vPres h) (vAnc h)
              (fun i c' j => match vertAt h i with
                | some v => (match nbrOf (hostOf v) c' with
                    | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                    | none => 0) / R
                | none => 0)
              (cellTuple I_seam I_vert h sp))) =
      (∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R) *
      ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2),
        (∏ v : Fin numVerts,
          locVertBulk (deg' v) (extDeg v) (bwLoc' v) (tables' v)
            (fun p => x (vExtBit v p))
            (fun q => Fin.elim0 ⟨q.1, by
              have h0 : ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j % R = 0 := by
                refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => ?_
                dsimp only [bwLoc']; exact Nat.mul_mod_left _ _
              omega⟩)
            (fun sp => ⟨(I_vert v sp).1, by rw [← hqV_eq v]; exact (I_vert v sp).2⟩)) *
        (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
          ∏ h ∈ Occ, ∏ sp : Fin R,
            locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
              (fun s => ⟨(cellTuple I_seam
                (fun v sp => ⟨(I_vert v sp).1, by
                  have h1 : (∑ c', ∑ j, (match nbrOf (hostOf v) c' with
                    | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                    | none => 0) / R) = qV' v := by
                    rw [hqV_eq v]; refine Finset.sum_congr rfl fun c' _ =>
                      Finset.sum_congr rfl fun j _ => by rw [hbwLoc'_eq v c' j]
                  rw [h1]; exact (I_vert v sp).2⟩) h sp s).1, by
                rw [← hQloc_eq h]; exact (cellTuple I_seam _ h sp s).2⟩))) ∧
    -- (12c.2) Step-10b inner seam-factorization identity
    (∀ {K : Type} [Field K]
    {D g M_gen N_gen R numHost numVerts : ℕ}
    (_hg : 1 ≤ g) (_hMgen_pos : 1 ≤ M_gen) (_hR : 1 ≤ R)
    (adj : Fin numHost → Fin numHost → Bool)
    (_hAdjSym : ∀ u v, adj u v = adj v u)
    (_hAdjIrr : ∀ u, adj u u = false)
    (_hDegG : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (hostOf : Fin numVerts → Fin numHost)
    (occ : Fin numHost → Bool)
    (qV' : Fin numVerts → ℕ)
    (qSeam' : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true } → ℕ)
    (seamAt : Fin numHost → Fin g → Option { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true })
    (slotVert : Fin numHost → Fin (1 + 100 * D) → Option (Fin numVerts))
    (_hSlotVert_host : ∀ h i v, slotVert h i = some v → hostOf v = h)
    (h_vert : Fin numHost → Fin (1 + 100 * D) → ℕ)
    (_hh_vert_def : ∀ h i, h_vert h i = match slotVert h i with | some v => 8 * (qV' v) ^ 2 | none => 0)
    (h_seam : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true } → ℕ)
    (_hh_seam_def : ∀ e, h_seam e = 8 * (qSeam' e) ^ 2)
    (h_cell : Fin numHost → Fin (1 + 100 * D + g) → ℕ)
    (_hh_cell_def : ∀ h s, h_cell h s =
      if hs : s.1 < 1 + 100 * D then h_vert h ⟨s.1, hs⟩
      else match seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
        | none => 0
        | some e => h_seam e)
    (qCell : Fin numHost → Fin (1 + 100 * D + g) → ℕ)
    (_hqCell_eq : ∀ h s, qCell h s = h_cell h s)
    (L_occ : ∀ h : Fin numHost, (∀ s : Fin (1 + 100 * D + g), StrictPart (qCell h s)) → K)
    (z_P : Fin (1 + 100 * D + g) → K)
    (ξ_P : Fin ((1 + 100 * D + g) * M_gen) → K)
    (_hzP_inj : Function.Injective z_P) (_hξP_inj : Function.Injective ξ_P)
    (_hdisjP : ∀ i κ, z_P i ≠ ξ_P κ)
    (α_cell : Fin numHost → Finset (Fin ((1 + 100 * D + g) * M_gen)) → K)
    (α_zero : Finset (Fin ((1 + 100 * D + g) * M_gen)) → K)
    (I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2))
    (ctFun :
      (∀ e : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true },
        Fin R → StrictPart (8 * (qSeam' e) ^ 2)) →
      ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin (1 + 100 * D + g)),
        StrictPart (qCell h s))
    (_hct_vert : ∀ I_seam h sp (i : Fin (1 + 100 * D)),
      (ctFun I_seam h sp ⟨i.1, by omega⟩).1 =
        match slotVert h i with | some v => (I_vert v sp).1 | none => ∅)
    (_hct_seam : ∀ I_seam h sp (r : Fin g),
      (ctFun I_seam h sp ⟨1 + 100 * D + r.1, by omega⟩).1 =
        match seamAt h r with | some e => (I_seam e sp).1 | none => ∅)
    (_hOcc_iff : ∀ h, occ h = true ↔ ∃ v : Fin numVerts, hostOf v = h)
    (_hUnocc_seam : ∀ h, occ h = false → ∀ e, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0)
    (_hSeamAt_inj : ∀ h r₁ r₂, seamAt h r₁ = seamAt h r₂ → seamAt h r₁ ≠ none → r₁ = r₂)
    (_hSeamAt_inc : ∀ h r e, seamAt h r = some e → e.1.1 = h ∨ e.1.2 = h)
    (_hSeamAt_surj : ∀ e, (∃ r : Fin g, seamAt e.1.1 r = some e) ∧ (∃ r : Fin g, seamAt e.1.2 r = some e))
    (_hSeamSum_lt : ∀ h, (∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) < 2 * M_gen)
    (_hCellNmax : ∀ h,
      (∑ i : Fin (1 + 100 * D), Nat.sqrt (h_vert h i)) +
      Nat.sqrt (g * ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) ≤ N_gen)
    (_hCellValid_all : ∀ h s, qCell h s % 2 = 0 ∧ qCell h s < 2 * M_gen)
    (_hα_cell : ∀ h (I : Fin (1 + 100 * D + g) → Finset ℕ),
      (∀ s, ∀ m ∈ I s, m < M_gen) → (∑ s : Fin (1 + 100 * D + g), (I s).card) ≤ N_gen →
      (∑ T : Finset (Fin ((1 + 100 * D + g) * M_gen)), α_cell h T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd (1 + 100 * D + g) κ, 0)) ++
            (List.finRange (1 + 100 * D + g)).flatMap fun s =>
              ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ((1 + 100 * D + g) * M_gen) s, m))) =
      if hEq : ∀ s : Fin (1 + 100 * D + g), (∑ m ∈ I s, (2 * m + 1)) = qCell h s then
        L_occ h (fun s => ⟨I s, hEq s⟩)
      else 0)
    (_hα0_eq : ∀ (I : Fin (1 + 100 * D + g) → Finset ℕ),
      (∀ s, ∀ m ∈ I s, m < M_gen) → (∑ s : Fin (1 + 100 * D + g), (I s).card) ≤ N_gen →
      (∑ T : Finset (Fin ((1 + 100 * D + g) * M_gen)), α_zero T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd (1 + 100 * D + g) κ, 0)) ++
            (List.finRange (1 + 100 * D + g)).flatMap fun s =>
              ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ((1 + 100 * D + g) * M_gen) s, m))) =
      if ∀ s : Fin (1 + 100 * D + g), (∑ m ∈ I s, (2 * m + 1)) = 0 then 1 else 0),
      let s_cell : ℕ := 1 + 100 * D + g
    let ν : ℕ := s_cell * M_gen
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let Occ := Finset.univ.filter (fun h : Fin numHost => occ h = true)
    (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
      ∏ h ∈ Occ, ∏ sp : Fin R, L_occ h (ctFun I_seam h sp)) =
    ∑ a_seam : ∀ e : SeamIdx, StrictPartPow R (R * (8 * (qSeam' e) ^ 2)),
      ∏ h ∈ Occ, ∏ sp : Fin R,
        ∑ T : Finset (Fin ν), α_cell h T *
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
              (List.finRange s_cell).flatMap fun s =>
                ((if hs : s.1 < 1 + 100 * D then
                    match slotVert h ⟨s.1, hs⟩ with
                    | some v => (I_vert v sp).1
                    | none => ∅
                  else
                    match seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
                    | some e => (a_seam e).1 sp
                    | none => ∅).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m))) := by
  sorry

end SimpleOmega94
