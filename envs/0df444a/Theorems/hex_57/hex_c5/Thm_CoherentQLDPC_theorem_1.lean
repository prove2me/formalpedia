-- Prove2me | Theorems.hex_57.hex_c5.Thm_CoherentQLDPC_theorem_1
-- name    : CoherentQLDPC.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:18.586413+00:00
-- url     : https://prove2.me/theorems/57c53bf8-a131-5643-9e80-dabd3330d4dd
-- title:
--   Theorem 1 — optimal recovery threshold with error $C\sqrt n\,e^{-cd_n}$
-- statement:
--   Consider a family of stabilizer qLDPC codes (generator weight at most $w$, every qubit in at most $\ell$ generators, block length $n\to\infty$) with distance $d_n\ge c_d\log n$ for some $c_d>0$, and local coherent errors of depth $D$ and support bound $r$.
--
--   **Theorem 1 (optimal recovery threshold).** There are constants $\eta_{\rm th}>0$, $C>0$ and $c>0$ such that
--   $$\sup_U\varepsilon^\star_n(U,\eta)\le C\sqrt n\,e^{-c\,d_n}$$
--   for every member of the family and every $|\eta|<\eta_{\rm th}$, the supremum being over all local coherent errors at angle $\eta$.
--
--   The constants do not depend on $n$, $\eta$ or $U$; this uniform exponential form complements Theorem 14, whose rate degenerates at its threshold.
--
--   Differences from the source:
--   - generalization: a code family with one member for each block length n, n → ∞ → a sequence of codes indexed by i with block lengths N i → ∞; reason: every family of the paper is such a sequence (N i = the i-th block length); the statements only use the members and n → ∞
--   - generalization: d_n is the distance of the n-th code → any d_i ≥ 1 such that every Pauli of weight < d_i commuting with all generators acts on the code space as a scalar; reason: the true distance satisfies this (and is ≥ 1); the bounds decrease in d_i, so the statement with the true distance follows
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - reading: d_n = Ω(log n) → ∃ c_d > 0 with d_i ≥ c_d log N_i for every i; reason: the form used by the threshold formulas (B70), (C41)
--   - reading: "there exist constants" after "suppose a family" → the constants are chosen after the family and before i, η and U; reason: the quantifier order of the statement; the proof's constants depend on the family only through w, ℓ, D, r, c_d
--   - encoding: sup_U ε ≤ b → ∀ U, ε ≤ b; reason: a bound on every element is a bound on the supremum
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 1, eq. (3), p. 3

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix Filter
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 1 (optimal recovery threshold, informal)**, arXiv:2609.20537v1, p. 3. For a stabilizer
qLDPC family (generator weight `≤ w`, qubit degree `≤ ℓ`, block lengths `N i → ∞`) whose distance
satisfies `d_n ≥ c_d log n` for some `c_d > 0`, there are constants `η_th > 0`, `C > 0`, `c > 0`
such that `sup_U ε⋆_n(U, η) ≤ C √n e^{−c d_n}` for every member and every `|η| < η_th`, the
supremum over all local coherent errors of depth `D` and support bound `r` (3). -/
theorem theorem_1 (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i))
    (hΩ : ∃ cd : ℝ, 0 < cd ∧ ∀ i, cd * Real.log (N i) ≤ d i) :
    ∃ ηth Cc c : ℝ, 0 < ηth ∧ 0 < Cc ∧ 0 < c ∧
      ∀ (i : ℕ) (η : ℝ), |η| < ηth → ∀ U : Circuit (N i) D r,
        optErrCoherent (C i) U η ≤
          ENNReal.ofReal (Cc * Real.sqrt (N i) * Real.exp (-(c * d i))) := by sorry

end CoherentQLDPC
