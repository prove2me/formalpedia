-- Prove2me | Theorems.hex_91.hex_06.Thm_CoherentQLDPC_theorem_2
-- name    : CoherentQLDPC.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:17.08774+00:00
-- url     : https://prove2.me/theorems/9106c740-226f-5016-8f39-74b9fa3aff05
-- title:
--   Theorem 2 — minimum-weight decoding threshold with error $C_{\rm MW}\,n\,e^{-c_{\rm MW}d_n}$
-- statement:
--   Consider a family of stabilizer qLDPC codes (generator weight at most $w$, every qubit in at most $\ell$ generators, block length $n\to\infty$) with distance $d_n\ge c_d\log n$ for some $c_d>0$, and local coherent errors of depth $D$ and support bound $r$.
--
--   **Theorem 2 (minimum-weight decoding threshold).** There are constants $\eta^{\rm MW}_{\rm th}>0$, $C_{\rm MW}>0$ and $c_{\rm MW}>0$ such that
--   $$\sup_U\varepsilon^{\rm MW}_n(U,\eta)\le C_{\rm MW}\,n\,e^{-c_{\rm MW}d_n}$$
--   for every member of the family and every $|\eta|<\eta^{\rm MW}_{\rm th}$, the supremum being over all local coherent errors at angle $\eta$.
--
--   The threshold persists for a concrete decoder that needs no knowledge of the noise.
--
--   Differences from the source:
--   - generalization: a code family with one member for each block length n, n → ∞ → a sequence of codes indexed by i with block lengths N i → ∞; reason: every family of the paper is such a sequence (N i = the i-th block length); the statements only use the members and n → ∞
--   - generalization: d_n is the distance of the n-th code → any d_i ≥ 1 such that every Pauli of weight < d_i commuting with all generators acts on the code space as a scalar; reason: the true distance satisfies this (and is ≥ 1); the bounds decrease in d_i, so the statement with the true distance follows
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - reading: d_n = Ω(log n) → ∃ c_d > 0 with d_i ≥ c_d log N_i for every i; reason: the form used by the threshold formulas (B70), (C41)
--   - reading: "there exist constants" after "suppose a family" → the constants are chosen after the family and before i, η and U; reason: the quantifier order of the statement; the proof's constants depend on the family only through w, ℓ, D, r, c_d
--   - reading: R^MW: a fixed minimum-weight correction C_s per syndrome, decoded with V† and extended arbitrarily to a CPTP map → every choice of minimum-weight corrections C_s and every CPTP map R with R(|s⟩⟨s| ⊗ Π_s Y Π_s) = R_s(Y); reason: the decoder is not unique; the statement holds for each admissible choice
--   - encoding: sup_U ε ≤ b → ∀ U, ε ≤ b; reason: a bound on every element is a bound on the supremum
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 2, eq. (4), p. 3

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight

open Matrix Filter
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 2 (minimum-weight decoding threshold, informal)**, arXiv:2609.20537v1, p. 3. For a
stabilizer qLDPC family with `d_n ≥ c_d log n` for some `c_d > 0`, there are constants
`η^MW_th > 0`, `C_MW > 0`, `c_MW > 0` such that `sup_U ε^MW_n(U, η) ≤ C_MW n e^{−c_MW d_n}` for every
member and every `|η| < η^MW_th` (4), for every choice of minimum-weight corrections and decoder. -/
theorem theorem_2 (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i))
    (hΩ : ∃ cd : ℝ, 0 < cd ∧ ∀ i, cd * Real.log (N i) ≤ d i) :
    ∃ ηth Cmw cmw : ℝ, 0 < ηth ∧ 0 < Cmw ∧ 0 < cmw ∧
      ∀ (i : ℕ) (η : ℝ), |η| < ηth → ∀ (U : Circuit (N i) D r)
        (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
          ∀ R, (C i).IsMWRecovery Cs R →
            (C i).decErr R ((C i).channelU (U.unitary η)) ≤
              ENNReal.ofReal (Cmw * N i * Real.exp (-(cmw * d i))) := by sorry

end CoherentQLDPC
