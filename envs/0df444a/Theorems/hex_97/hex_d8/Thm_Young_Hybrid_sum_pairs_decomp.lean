-- Prove2me | Theorems.hex_97.hex_d8.Thm_Young_Hybrid_sum_pairs_decomp
-- name    : Young.Hybrid.sum_pairs_decomp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:38.144783+00:00
-- url     : https://prove2.me/theorems/97d849d8-c268-515d-b51e-f4999cb92376
-- title:
--   Pairs of characters mod R, by the conductor r' of chi1^-1chi2
-- statement:
--   **Pairs of characters mod $R$, by the conductor $r'$ of $\chi _1^{-1}\chi _2$** (Lemma 4.9 for a general kernel): $Σ_{\chi _1, \chi _2} H(\chi _1, \chi _2) = Σ_{r' \mid  R} pairAvg H r'$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `CharPairs`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharPairs.lean#L181-L198

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q r : ℕ} [NeZero q] [NeZero r]

theorem Young.Hybrid.sum_pairs_decomp {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) :
    ∑ χ₁, ∑ χ₂, H χ₁ χ₂ =
      ∑ r' ∈ R.divisors.attach, pairAvg H r' (Nat.dvd_of_mem_divisors r'.2) := by sorry
