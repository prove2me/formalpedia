-- Prove2me | Theorems.hex_d1.hex_9f.Thm_Young_Hybrid_sum_pairs_factorsThrough
-- name    : Young.Hybrid.sum_pairs_factorsThrough
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:45.691905+00:00
-- url     : https://prove2.me/theorems/d19f66f1-4691-58ae-bc69-fcbc978ce547
-- title:
--   Pairs with chi1^-1 chi2 of level r
-- statement:
--   Pairs with $\chi _1^{-1} \chi _2$ of level $r$: $\chi _2 = \chi _1 \psi $ with $\psi  \in  G_r$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `CharPairs`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharPairs.lean#L30-L47

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q r : ℕ} [NeZero q] [NeZero r]
open scoped Classical

theorem Young.Hybrid.sum_pairs_factorsThrough (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).FactorsThrough r), F χ₁ χ₂ =
      ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) := by sorry
