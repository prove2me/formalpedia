-- Prove2me | Theorems.hex_bf.hex_38.Thm_CongruencyTU_lemma_7_ram
-- name    : CongruencyTU.lemma_7_ram
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T08:33:51.73831+00:00
-- url     : https://prove2.me/theorems/bf38c13e-e00f-584f-b82c-b4c94c6f0072
-- title:
--   Strongly polynomial integer RAM implementation of the Lemma 7 reference algorithm
-- statement:
--   Construct a single deterministic integer RAM program and two natural-coefficient polynomials satisfying the time and bit bounds of DetRunOK. On each valid Lemma 7 input consisting of a totally unimodular matrix, right-hand side and two feasible integer points, assume the reference algorithm satisfies TraceBound. The program must produce exactly the list returned by the indexed tableau algorithm on that input, including its order of vectors, multiplicities and tie breaking.
--
--   The companion theorem CongruencyTU.lemma_7_reference supplies the trace bounds and the mathematical meaning of the output. The implementation must account for the entire run, including input handling, intermediate register sizes and output encoding.
-- source:
--   Auxiliary formalization for Lemma 7, p. 5 of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The reference algorithm and its implementation split are specific to this Lean development.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_8f.hex_c5.Def_CongruencyTU_Lemma7Flat

open Matrix CongruencyTU CongruencyTURam.M01F

theorem CongruencyTU.lemma_7_ram :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
      (b : Fin k → ℤ) (x₀ y : Fin n → ℤ), T.IsTotallyUnimodular → T *ᵥ x₀ ≤ b → T *ᵥ y ≤ b →
      let I := ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec x₀ ++ encVec y)
      TraceBound k n I x₀ y →
      DetRunOK P I p q ∧ detOut P I p = outF k n (initOS k n I) := by sorry
