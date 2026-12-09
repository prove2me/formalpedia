-- Prove2me | Theorems.hex_79.hex_f7.Thm_GlobalTheory_T_exists_nonzero_cuspSection_large_evenScalarWeight
-- name    : GlobalTheory.T.exists_nonzero_cuspSection_large_evenScalarWeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:52:28.083053+00:00
-- url     : https://prove2.me/theorems/79f73f1e-8e8e-5a20-b75e-2ca6b1f4a521
-- title:
--   T: exists nonzero cusp Section large even Scalar Weight
-- statement:
--   The T construction uses the exists nonzero cusp Section large even Scalar Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroCuspSectionLargeEvenScalarWeightStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroCuspSectionLargeEvenScalarWeightStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroCuspSectionLargeEvenScalarWeight
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroCuspSectionLargeEvenScalarWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nonzero_cuspSection_large_evenScalarWeight : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), 0 < X.p0 → X.p0 < r → (∀ n : ℕ, Even n → ∀ γ ∈ X.Γ, X.χ (fun (τ : X.Ψ) (j : Fin r) => if X.p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)) γ = 1) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Even n ∧ ∃ P ∈ X.SS (fun (τ : X.Ψ) (j : Fin r) => if X.p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)), ∃ y ∈ X.dom, P y ≠ 0 := by sorry
