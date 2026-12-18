-- Prove2me | Theorems.hex_90.hex_4c.Thm_GlobalTheory_LowDat_Quot_act_tmul
-- name    : GlobalTheory.LowDat.Quot.act_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:45:50.358513+00:00
-- url     : https://prove2.me/theorems/904c54c9-0b4c-54e8-bb9f-6587f96bb754
-- title:
--   Quot: act tmul
-- statement:
--   The Quot construction uses the act tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L278-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerDatumOfIsotropicSaturated.lean#L278-L279

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PEqQOfNeg
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul


set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.Quot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.LowDat.Quot.act_tmul (M : Type) [AddCommGroup M] [Module (𝓞 E) M] (a : 𝓞 E) (r : ℝ) (x : M) :
    act M a (r ⊗ₜ x) = r ⊗ₜ (a • x) := by sorry
