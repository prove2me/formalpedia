-- Prove2me | Theorems.hex_9d.hex_c0.Thm_SimpleOmega94_local_conc_step7
-- name    : SimpleOmega94.local_conc_step7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T21:14:53.269918+00:00
-- url     : https://prove2.me/theorems/9dc05abf-2f6a-5fac-adea-214c34f98e1d
-- title:
--   Local Arity Concentration Step 7: Concrete Bit-Coding, Input Padding, Sphere-B Seam Elimination, and Parameter Bounds
-- statement:
--   This helper theorem provides the concrete bit-encoding and input-padding layer, the unified Sphere-B seam-elimination and single-step potential inequalities, and the complete parameter/numerical bound package for Lemma 7.5 (`SimpleOmega94.local_arity_concentration`):
--
--   1. **Concrete $8 q^2$ strict-partition bit-coding and remainder-free input network padding `(7a)`:**
--      - There exists a concrete family of injective strict-partition encodings $\mathrm{encOfQ}_q : \{0,1\}^q \hookrightarrow \mathrm{StrictPart}(8 q^2)$ with $8 q^2$ even and $\lfloor\sqrt{8 q^2}\rfloor \le 3 q$.
--      - For any arity parameters $D, g \ge 1$ and color count $\mathrm{numCols}$, there is a purely local table wrapper `padTable` (depending only on a vertex's own degree, external degree, local neighbor-bundle matrix `myBW`, and table) such that for every canonically bundled input network $\mathcal{N}$ on a distance-$2$-colored host graph of max degree $\le g$ with parameters satisfying $R a_{\mathrm{sc}} \le T \le 2 R a_{\mathrm{sc}}$, $10000(g+1)D \le a_{\mathrm{sc}}$, at most $W/(D T)$ occupied hosts, at most $100 D$ vertices and total degree $\le 100 D T$ per host, and $\sum_v (\deg v)^2 \le W T$, rounding every bundle width up to a multiple of $R$,
--        $$
--        \mathrm{inBundleW}'(u,v) := \left\lceil \frac{\mathrm{inBundleW}(u,v)}{R} \right\rceil R,
--        $$
--        yields a canonically bundled network $\mathcal{N}'$ with zero remainder wires ($\mathrm{inBundleW}'(u,v) \equiv 0 \pmod{R}$), exact evaluation equivalence $\mathcal{N}'.\mathrm{eval}(x) = \mathcal{N}.\mathrm{eval}(x)$ for all $x \in \{0,1\}^{n_{\mathrm{ext}}}$, and explicit initial bulk energy bounds on the per-vertex and per-seam quotient counts $q'_V(v)$ and $q'_{\mathrm{seam}}(e)$ (including per-cell $L^1$ bound $\le 1000(g+1)D a_{\mathrm{sc}}$, global $L^2$ bulk bound $T \sum_v 8 R (q'_V(v))^2 \le 65 W R a_{\mathrm{sc}}^2$, and global seam-width sum $\sum_e R q'_{\mathrm{seam}}(e) \le 11 W$).
--
--   2. **Unified Sphere-B seam elimination and single-step potential inequalities `(7b)`:**
--      - Over $K / \mathbb{F}_p$ with injective sites $\zeta : \mathrm{Fin}\,S \to K$, active set $\mathrm{activeB}$, distinct seam and collector sites $e_{\mathrm{seam}}, o_c \in \mathrm{activeB}$, and initial energies $E_B$ supported on $\mathrm{activeB}$ with $E_B(e_{\mathrm{seam}}) = 0$, eliminating a temporary Sphere-B fusion insertion of energy $E'_B$ (via `twoPt` from `cauchy_cluster_fusion` of width $m_B$ across $2 R'$ species) decomposes into a finite branch sum over `BOut` that restores $E''_B(e_{\mathrm{seam}}) = 0$, depends only on $I_B$ at the updated target and cleared sites, preserves twin parity across the $R'$ twin pairs, and satisfies the weighted potential bound
--        $$
--        E''_B(o_c) + c_w \sum_{u \in \mathrm{activeB} \setminus \{o_c\}} E''_B(u) \;\le\; E_B(o_c) + c_w \sum_{u \in \mathrm{activeB} \setminus \{o_c\}} E_B(u) + c_w m_B
--        $$
--        for every $c_w \ge 3$ (preventing any seam-energy leakage into $o_c$).
--      - Exact natural-number single-step potential inequalities are provided for coupled Sphere-A/Sphere-B departures (`H(s)`), Sphere-A arrivals (`K(t)`), and site expirations, proving non-seam bounded growth, collector energy bounds with factor $(1 + 5 g)$ or $(2 g + 1)$, and strict Sphere-A descent (or impossibility of seam landing during expiration).
--
--   3. **Complete parameter selection and Lemma 7.5(1)–(2) numerical bound package `(7c)`:**
--      For every prime $p$ and integers $g, \ell_{\mathrm{ar}} \ge 1$ with $c := 2\ell_{\mathrm{ar}} + 25$, there exist $D_0, C \ge 1$ such that for every $D \ge D_0$ there is a $p$-power $F = p^{e_F}$ (determining $a_{\mathrm{sc}} = F^3$, $M_{\mathrm{gen}}$, $\nu$) and for every $b_0 \ge 1$ a $p$-power $b = p^{e_b} = F P \ge b_0$ (determining $T_0$) such that for all $T \ge T_0$ and $W \ge 1$, every auxiliary scale ($R_{\mathrm{blk}}, R', R, H_{\mathrm{en}}, w_{\min}, E_{B,\mathrm{tot},\mathrm{cap}}$) satisfies all Sphere-B relay width bounds, frozen-anchor count/max/$L^2$/$L^1$ bounds, active-vertex max-arity and slot-count bounds, and global active arity sum bounds required by Lemma 7.5(1)–(2).

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_53.hex_ec.Thm_SimpleOmega94_local_conc_step5
import Theorems.hex_d1.hex_b9.Thm_SimpleOmega94_local_conc_step6
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 7 (Concrete `8 q^2` bit-coding & input padding, unified Sphere-B seam
elimination & single-step potential inequalities, and parameter/arithmetic bound package):**
Exports the three remaining algebraic and numerical engines for `Sol_SimpleOmega94_local_arity_concentration.lean`:
- **(7a)** Concrete even-energy embedding `encOfQ q : (Fin q → Bool) ↪ StrictPart (8 * q ^ 2)`
  with `Nat.sqrt (8 * q ^ 2) ≤ 3 * q`, together with exact input network padding
  (`inBundleW' u v = ((inBundleW u v + R - 1) / R) * R`, eliminating all remainder wires
  `remV' v = 0` while preserving `𝒩'.eval x = 𝒩.eval x` via a purely local table wrapper `padTable`)
  and exact `ℕ` initial bulk energy bounds.
- **(7b)** Unified Sphere-`B` seam elimination (`seam_elim_B`, combining `local_conc_step6.3` for
  `E'_B < m_B` and `local_conc_step3.3d` with `seams = {e}` and `L_A = m_B + 1` for `m_B ≤ E'_B`,
  restoring `E_B(e) = 0` with zero seam-energy leakage into `o_c` and proving the pure-`ℕ` weighted
  potential inequality), plus exact single-move departure / arrival / expiration potential inequalities.
- **(7c)** Complete parameter selection (`D₀, C, c`, `p`-powers `F, b, P`, `a_sc, M_ch, U, ν, K_exp, T₀`)
  and arithmetic bound package discharging every frozen-anchor, active-vertex, bundle-width, and
  slot-count inequality of Lemma 7.5(1)–(2). -/
theorem local_conc_step7 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    -- (7a) Concrete `hOfQ q = 8 * q^2` embedding + input network padding (`remV' = 0`) + energy bounds
    (∃ encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (8 * q ^ 2),
      (∀ q : ℕ, (8 * q ^ 2) % 2 = 0) ∧
      (∀ q : ℕ, Nat.sqrt (8 * q ^ 2) ≤ 3 * q) ∧
      (∀ (D g numCols : ℕ) (_hD : 1 ≤ D) (_hg : 1 ≤ g),
        ∃ padTable :
            ∀ (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
              (myBW : Fin numCols → Fin (100 * D) → ℕ),
              ((Fin myDeg → Bool) → K) →
              (Fin (myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
                ((myBW c' j + R - 1) / R) * R) → Bool) → K,
          ∀ (K : Type) [Field K] (R W T a_sc numHost nExt : ℕ),
            1 ≤ R → 1 ≤ W → 1 ≤ T → 1 ≤ a_sc →
            T ≤ 2 * R * a_sc → R * a_sc ≤ T → 10000 * (g + 1) * D ≤ a_sc →
            ∀ (adj : Fin numHost → Fin numHost → Bool),
              (∀ u v, adj u v = adj v u) →
              (∀ u, adj u u = false) →
              (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
              ∀ (col : Fin numHost → Fin numCols),
                (∀ u v, u ≠ v →
                  (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
                ∀ (numVerts numIntEdges : ℕ)
                  (deg : Fin numVerts → ℕ)
                  (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                  (hInt : ∀ e : Fin numIntEdges,
                    (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                      wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                  (_hIntPos : ∀ e : Fin numIntEdges,
                    1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                      wire vp.1 vp.2 = Sum.inl e).card)
                  (hExt : ∀ b : Fin nExt,
                    (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                      wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                  (hostOf : Fin numVerts → Fin numHost)
                  (locIdx : Fin numVerts → Fin (100 * D))
                  (isAnchor : Fin numVerts → Bool)
                  (extDeg : Fin numVerts → ℕ)
                  (inBundleW : Fin numVerts → Fin numVerts → ℕ),
                  (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) →
                  (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) →
                  (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) →
                  (∀ v, isAnchor v = false → extDeg v = 0) →
                  (∀ u v, inBundleW u v = inBundleW v u) →
                  (∀ u, inBundleW u u = 0) →
                  (∀ u v, 0 < inBundleW u v →
                    hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) →
                  (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) →
                  (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) →
                  (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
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
                      wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) →
                  (Finset.univ.image hostOf).card ≤ W / (D * T) →
                  (∀ h : Fin numHost,
                    (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D) →
                  (∀ h : Fin numHost,
                    (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * D * T) →
                  (∑ v : Fin numVerts, (deg v) ^ 2) ≤ W * T →
                  let inBundleW' : Fin numVerts → Fin numVerts → ℕ :=
                    fun u v => ((inBundleW u v + R - 1) / R) * R
                  let deg' : Fin numVerts → ℕ :=
                    fun v => extDeg v + ∑ u : Fin numVerts, inBundleW' v u
                  let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                    @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                      (Classical.propDecidable _)
                      (fun hex => some (Classical.choose hex)) (fun _ => none)
                  let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
                    @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
                      (Classical.propDecidable _)
                      (fun hex => some (Classical.choose hex)) (fun _ => none)
                  let bwLoc (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
                    match nbrOf (hostOf v) c' with
                    | none => 0
                    | some h' => match vertAt h' j with
                      | none => 0
                      | some u => inBundleW v u
                  let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
                  let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
                  let qSeam' (e : SeamIdx) : ℕ :=
                    ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
                      ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
                        inBundleW' v u / R
                  ∃ (numIntEdges' : ℕ)
                    (wire' : ∀ v : Fin numVerts, Fin (deg' v) → Fin numIntEdges' ⊕ Fin nExt)
                    (hInt' : ∀ e : Fin numIntEdges',
                      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                        wire' vp.1 vp.2 = Sum.inl e).card ≤ 2)
                    (hIntPos' : ∀ e : Fin numIntEdges',
                      1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                        wire' vp.1 vp.2 = Sum.inl e).card)
                    (hExt' : ∀ b : Fin nExt,
                      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                        wire' vp.1 vp.2 = Sum.inr b).card ≤ 1)
                    (hDegEq : ∀ v : Fin numVerts,
                      deg' v = extDeg v + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
                        ((bwLoc v c' j + R - 1) / R) * R),
                    (∀ u v, inBundleW' u v = inBundleW' v u) ∧
                    (∀ u, inBundleW' u u = 0) ∧
                    (∀ u v, inBundleW' u v % R = 0) ∧
                    (∀ u v, 0 < inBundleW' u v →
                      hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                    (∀ v p b, wire' v p = Sum.inr b → isAnchor v = true) ∧
                    (∀ v (p : Fin (deg' v)), p.1 < extDeg v ↔ ∃ b, wire' v p = Sum.inr b) ∧
                    (∀ v (p : Fin (deg' v)) (q : Fin (deg v)) (b : Fin nExt),
                      p.1 = q.1 → p.1 < extDeg v →
                      (wire' v p = Sum.inr b ↔ wire v q = Sum.inr b)) ∧
                    (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW' v u →
                      ∃ (e : Fin numIntEdges') (pv : Fin (deg' v)) (pu : Fin (deg' u)),
                        pv.1 = extDeg v +
                          (∑ u' ∈ Finset.univ.filter (fun u' =>
                            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                            inBundleW' v u') + j ∧
                        pu.1 = extDeg u +
                          (∑ v' ∈ Finset.univ.filter (fun v' =>
                            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                            inBundleW' u v') + j ∧
                        wire' v pv = Sum.inl e ∧ wire' u pu = Sum.inl e) ∧
                    (∀ v : Fin numVerts,
                      qV' v ≤ deg v / R + 100 * (g + 1) * D ∧
                      qV' v ≤ 201 * D * a_sc ∧
                      8 * (qV' v) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2)) ∧
                    (∀ e : SeamIdx,
                      qSeam' e ≤ 201 * D * a_sc ∧
                      8 * (qSeam' e) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2) ∧
                      8 * R * (qSeam' e) ^ 2 ≤ 650000 * D ^ 2 * (R * a_sc ^ 2)) ∧
                    (∀ (h : Fin numHost),
                      (∀ v : Fin numVerts, hostOf v ≠ h) →
                      ∀ e : SeamIdx, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0) ∧
                    (∀ (h : Fin numHost),
                      (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), 3 * qV' v) +
                      (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h),
                        3 * qSeam' e) ≤ 1000 * (g + 1) * D * a_sc) ∧
                    (T * (∑ v : Fin numVerts, 8 * R * (qV' v) ^ 2) ≤ 65 * W * (R * a_sc ^ 2)) ∧
                    (∑ e : SeamIdx, R * qSeam' e ≤ 11 * W) ∧
                    (∀ (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool),
                      let 𝒩 : TensorNet K nExt :=
                        { numVerts := numVerts, numIntEdges := numIntEdges, deg := deg,
                          wire := wire, int_deg_le_two := hInt, ext_deg_le_one := hExt,
                          table := tables }
                      let 𝒩' : TensorNet K nExt :=
                        { numVerts := numVerts, numIntEdges := numIntEdges', deg := deg',
                          wire := wire', int_deg_le_two := hInt', ext_deg_le_one := hExt',
                          table := fun v bits =>
                            padTable K R (deg v) (extDeg v) (bwLoc v) (tables v)
                              (fun p => bits ⟨p.1, (hDegEq v).symm ▸ p.2⟩) }
                      𝒩'.eval x = 𝒩.eval x))) ∧
    -- (7b) Unified Sphere-`B` seam elimination (`step3.3d` + `step6.3`) & single-step potential inequalities
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
        (_he : e_seam ∈ activeB) (_ho : o_c ∈ activeB) (_hne : e_seam ≠ o_c)
        (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ),
        E_B e_seam = 0 →
        (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
        let E_tot := ∑ u ∈ activeB, E_B u
        let BOut :=
          (Σ k : Fin S, (Fin (k.1 + 1) → Fin S) × (Fin (k.1 + 1) → Fin (E_tot + m_B + 1))) ⊕
          (Fin S × Fin (E_tot + 3 * m_B + 1))
        ∃ (bValid : BOut → Bool)
          (bTarget : BOut → Fin S)
          (bCleared : BOut → Finset (Fin S))
          (bNewE : BOut → ℕ)
          (bEval : ∀ br : BOut,
            StrictPartPow (2 * R') m_B →
            (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
            StrictPartPow (2 * R') (bNewE br) → K),
          (∀ br w_B I₁ I₂ F_out,
            (∀ u, (u = bTarget br ∨ u ∈ bCleared br) → I₁ u = I₂ u) →
            bEval br w_B I₁ F_out = bEval br w_B I₂ F_out) ∧
          (∀ br : BOut, bValid br = true →
            let E''_B : Fin S → ℕ := fun w =>
              if w = bTarget br then bNewE br
              else if w ∈ bCleared br then 0
              else E_B w
            bTarget br ∈ activeB.erase e_seam ∧
            e_seam ∈ bCleared br ∧
            bTarget br ∉ bCleared br ∧
            E''_B e_seam = 0 ∧
            (∀ u : Fin S, u ∉ activeB → E''_B u = 0) ∧
            (∀ c_w : ℕ, 3 ≤ c_w →
              E''_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E''_B u) ≤
                E_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E_B u) + c_w * m_B)) ∧
          ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
            (w_B : StrictPartPow (2 * R') m_B),
            (∀ (u : Fin S) (r : Fin R'),
              (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∀ r : Fin R',
              (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∑ F_B : StrictPartPow (2 * R') E'_B,
              if ∀ r : Fin R',
                  (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                        else ⟨(I_B w).1 sp', by simp [hw]⟩)))
              else 0) =
            ∑ br : BOut,
              if bValid br = true then
                ∑ F_out : StrictPartPow (2 * R') (bNewE br),
                  if ∀ r : Fin R',
                      (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    bEval br w_B I_B F_out *
                    (∏ sp' : Fin (2 * R'),
                      pfaffianList (cauchyPairEntry ζ)
                        (cauchyVerts
                          (m := fun w =>
                            if w = bTarget br then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                            else if w ∈ bCleared br then 0
                            else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                          (fun w =>
                            if ht : w = bTarget br then ⟨F_out.1 sp', by simp [ht]⟩
                            else if hc : w ∈ bCleared br then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                            else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
                  else 0
              else 0) ∧
     -- Exact single-step potential inequalities for `H(s)` departure, `K(t)` arrival, and expiration
     (∀ (P H_en g s_cnt m_A m_B E_A_u E_B_u E'_A E'_B : ℕ),
        1 ≤ P → 1 ≤ g → s_cnt ≤ g →
        let L_cut : ℕ := P * (m_A + H_en) + m_B + 1
        -- (i) Departure to non-collector non-seam
        ((P * E'_A + E'_B : ℤ) ≤ (P * (E_A_u + m_A) + E_B_u + m_B : ℤ) + 2 * (-1) →
          P * E'_A + E'_B ≤ P * (E_A_u + m_A) + E_B_u + m_B) ∧
        -- (ii) Departure to collector
        ((P * E'_A + E'_B : ℤ) ≤ (P * (E_A_u + m_A) + E_B_u + m_B : ℤ) + 2 * (s_cnt * (L_cut - 1) : ℤ) →
          P * E'_A + E'_B ≤ P * E_A_u + E_B_u + (1 + 5 * g) * (P * (m_A + H_en) + m_B)) ∧
        -- (iii) Departure to seam with `E_B_u = 0`
        (E_B_u = 0 →
          (P * E'_A + E'_B : ℤ) ≤ (P * (E_A_u + m_A) + E_B_u + m_B : ℤ) + 2 * (-(L_cut : ℤ)) →
          E'_A + m_A + 2 * H_en ≤ E_A_u)) ∧
     (∀ (H_en g s_cnt j E_A_u E'_A : ℕ),
        1 ≤ g → s_cnt ≤ g →
        let L_A : ℕ := j + H_en + 1
        ((E'_A : ℤ) ≤ (E_A_u + j : ℤ) + 2 * (-1) → E'_A ≤ E_A_u + j) ∧
        ((E'_A : ℤ) ≤ (E_A_u + j : ℤ) + 2 * (s_cnt * (L_A - 1) : ℤ) →
          E'_A ≤ E_A_u + (1 + 5 * g) * (j + H_en)) ∧
        ((E'_A : ℤ) ≤ (E_A_u + j : ℤ) + 2 * (-(L_A : ℤ)) → E'_A + j + 2 * H_en ≤ E_A_u)) ∧
     (∀ (P g s_cnt E_max m_A m_B E_A_e E'_A E'_B : ℕ),
        1 ≤ P → s_cnt ≤ g → E_A_e ≤ E_max →
        let L_exp_A : ℕ := E_max + m_A + 1
        let L_exp_AB : ℕ := P * (E_max + m_A + 1) + m_B + 1
        (¬ ((E'_A : ℤ) ≤ (E_A_e + m_A : ℤ) + 2 * (-(L_exp_A : ℤ)))) ∧
        ((E'_A : ℤ) ≤ (0 + m_A : ℤ) + 2 * (s_cnt * (L_exp_A - 1) : ℤ) →
          E'_A ≤ (2 * g + 1) * (E_max + m_A)) ∧
        (¬ ((P * E'_A + E'_B : ℤ) ≤ (P * (E_A_e + m_A) + 0 + m_B : ℤ) + 2 * (-(L_exp_AB : ℤ)))) ∧
        ((P * E'_A + E'_B : ℤ) ≤ (P * (0 + m_A) + 0 + m_B : ℤ) + 2 * (s_cnt * (L_exp_AB - 1) : ℤ) →
          P * E'_A + E'_B ≤ (2 * g + 1) * (P * (E_max + m_A + 1) + m_B)))) ∧
    -- (7c) Complete parameter selection & Lemma 7.5(1)-(2) numerical bound package
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (g ℓ_ar : ℕ), 1 ≤ g → 1 ≤ ℓ_ar →
      let c : ℕ := 2 * ℓ_ar + 25
      ∃ (D₀ C : ℕ), 1 ≤ D₀ ∧ 1 ≤ C ∧
        ∀ (D : ℕ), D₀ ≤ D →
          let M_ch : ℕ := D ^ (2 * ℓ_ar + 10)
          let U : ℕ := D ^ 4
          let s_cell : ℕ := 1 + 100 * D + g
          let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
          ∃ (e_F : ℕ),
            let F : ℕ := p ^ e_F
            let a_sc : ℕ := F ^ 3
            let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
            let ν : ℕ := s_cell * M_gen
            1 ≤ e_F ∧
            max (D ^ (1000 * (ℓ_ar + 1))) (10000 * (g + 1) * D) ≤ F ∧
            1 < ν ∧
            ∀ (b₀ : ℕ), 1 ≤ b₀ →
              ∃ (e_b : ℕ),
                let b : ℕ := p ^ e_b
                let e_P : ℕ := e_b - e_F
                let P : ℕ := p ^ e_P
                let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
                let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
                e_F < e_b ∧ b₀ ≤ b ∧ b = F * P ∧ 1 ≤ T₀ ∧
                (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b ∧
                ∀ (T W : ℕ), T₀ ≤ T → 1 ≤ W →
                  let R_blk : ℕ := T / (a_sc * b * M_ch)
                  let R' : ℕ := R_blk * M_ch
                  let R : ℕ := R' * b
                  let H_en : ℕ := R * a_sc ^ 2
                  let w_min : ℕ := (T + D ^ c - 1) / D ^ c
                  let E_B_tot_cap : ℕ :=
                    Nat.ceil (2 * (R_blk : ℝ) *
                      (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                      (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
                        ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
                  1 ≤ R_blk ∧ 1 ≤ R' ∧ 1 ≤ R ∧ 1 ≤ w_min ∧
                  T ≤ 2 * R * a_sc ∧ R * a_sc ≤ T ∧
                  w_min ≤ 2 * T / D ^ c ∧
                  R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min ∧
                  2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en ∧
                  M_ch * E_B_tot_cap ≤ P * H_en ∧
                  -- Sphere-`B` relay width bound (`≤ w_min`)
                  (∀ E_B : ℕ, E_B ≤ P * (2 * g + 1) * 700000 * D ^ 2 * H_en →
                    3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
                  -- Frozen-anchor count, max, L², and L¹ bounds
                  (∀ (nFrz : ℕ) (E_frz ext_frz : Fin nFrz → ℕ)
                      (w_frz : Fin nFrz → ℕ),
                    nFrz ≤ 2 * (W / (D * T)) →
                    (∀ a, E_frz a ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en) →
                    T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
                    (∀ a, ext_frz a ≤ 100 * D * T) →
                    (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
                    (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
                      M_ch * (2 * K_exp * U + 4) * w_min) →
                    nFrz ≤ C * W / (D * T) ∧
                    (∀ a, w_frz a ≤ C * D * T) ∧
                    (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
                    (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ∧
                  -- Active-vertex max arity, total arity, and per-cell slot count bounds
                  (∀ (E_cell : ℕ),
                    E_cell ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
                    2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                      K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                      g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
                      (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
                  (2 * w_min ≤ T / D ^ ℓ_ar) ∧
                  (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
                  -- Global active arity sum bound
                  (∀ (sumFrzAr sumSeamR : ℕ),
                    sumFrzAr ≤ C * W →
                    sumSeamR ≤ 11 * W →
                    (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
                      (sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch) +
                    (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
                    (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
                      C * W * (1 + Nat.log 2 D) ^ 2)) := by
  sorry

end SimpleOmega94
