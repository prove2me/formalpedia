-- Prove2me | Theorems.hex_b3.hex_cc.Thm_GlobalTheory_T_finsum_log_gaussAbs_le_fractionalIdeal_index
-- name    : GlobalTheory.T.finsum_log_gaussAbs_le_fractionalIdeal_index
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:57:34.080523+00:00
-- url     : https://prove2.me/theorems/b3cc50d6-51ec-5599-b84a-c24368134e9b
-- title:
--   T: finsum log gauss Abs le fractional Ideal index
-- statement:
--   The T construction uses the finsum log gauss Abs le fractional Ideal index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLogGaussAbsLeFractionalIdealIndexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumLogGaussAbsLeFractionalIdealIndexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_98.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndex
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_17.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finsum_log_gaussAbs_le_fractionalIdeal_index : ∀ (F : Type) [Field F] [NumberField F] (τ : Type) (g : MvPolynomial τ F), g ≠ 0 → ∀ (I : Submodule (𝓞 F) F) (δ : F), δ ≠ 0 → 1 ≤ I → (∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y ∈ I, c • y ∈ (1 : Submodule (𝓞 F) F)) → (∀ m, coeff m g / δ ∈ I) → ∑ᶠ q : FinitePlace F, Real.log (gaussAbs q g) ≤ Real.log ((1 : Submodule (𝓞 F) F).toAddSubgroup.relIndex I.toAddSubgroup) + ∑ᶠ q : FinitePlace F, Real.log (q δ) := by sorry
