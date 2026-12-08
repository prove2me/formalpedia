-- Prove2me | Theorems.hex_ca.hex_83.Thm_PairwiseQHT_theorem_6
-- name    : PairwiseQHT.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:19.666978+00:00
-- url     : https://prove2.me/theorems/ca838f13-dc01-5af0-8c42-85e50409e972
-- title:
--   Theorem 6 — PGM pairwise reduction Err^pg_N ≤ 4 Σ_{i<j} Err^pg_ij (corrected: printed '=' → '≤')
-- statement:
--   For every finite family $A_1,\dots,A_N\ge0$ of positive trace-class operators on a complex Hilbert space of any dimension, the PGM error satisfies the dimension-independent pairwise bound
--   $$\mathrm{Err}^{\mathrm{pg}}_N\ \le\ 4\sum_{i<j}\mathrm{Err}^{\mathrm{pg}}_{ij},\qquad \mathrm{Err}^{\mathrm{pg}}_{ij}=\mathrm{Err}^{\mathrm{pg}}(A_i,A_j)\ \text{(priors kept)}.$$
--
--   Differences from the source:
--   - correction: Err^pg_N = 4 Σ_{i<j} Err^pg_ij (D1) → Err^pg_N ≤ 4 Σ_{i<j} Err^pg_ij; reason: the printed equality is false: N = 2, A_1 = A_2 = ρ/2 for a state ρ gives Err^pg_2 = 1/2 but 4 Err^pg_12 = 2; the statement calls it a "pairwise bound", the proof (D2) derives Err^pg_N ≤ 4 Σ Err★_ij ≤ 4 Σ Err^pg_ij, and Remark 8 (p. 11) reads "Theorem 6 gives C_{N,2} ≤ 4"
--   - reading: "in finite or infinite dimension" (A_i ≥ 0) → every complex Hilbert space H (no separability assumed), each A_i positive (0 ≤ A_i, Loewner order) and trace class (published IsModulusTraceClass); reason: the traces in Eqs. (2)-(3) need trace class; every trace-class operator has separable support, so allowing non-separable H changes no instance
--   - encoding: Tr of positive-operator products (real numbers) → real part of the basis-sum trace tr = basisOperatorTrace (published module QAlgorithms_Papers_Independent_Next46_P02); reason: the traces are real; same values
--   - encoding: M_i^pg = S^{-1/2} A_i S^{-1/2}, S^{-1/2} the inverse square root on supp S → pgm A i = the bounded self-adjoint operator M vanishing on ker S with S^{1/2} M S^{1/2} = A_i (IsPGMElement); reason: S^{-1/2} is unbounded in infinite dimension while M_i^pg is bounded; the characterization determines exactly the paper's operator (in finite dimension it is the matrix S^{-1/2}A_iS^{-1/2})
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Theorem 6, p. 9

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Theorem 6 (the PGM pairwise reduction), p. 9, with the printed
`=` of (D1) corrected to `≤`: for every finite family `A_1, …, A_N ≥ 0` (trace class) on a complex
Hilbert space of any dimension, `Err^pg_N ≤ 4 Σ_{i<j} Err^pg_ij`. -/
theorem theorem_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : ℕ} (A : Fin N → H →L[ℂ] H) (hA : ∀ i, 0 ≤ A i)
    (htc : ∀ i, IsModulusTraceClass (A i)) :
    errPGM A ≤ 4 * ∑ i, ∑ j ∈ Finset.Ioi i, errPGM ![A i, A j] := by sorry
