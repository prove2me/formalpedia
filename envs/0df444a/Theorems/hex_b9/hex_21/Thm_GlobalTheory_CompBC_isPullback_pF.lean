-- Prove2me | Theorems.hex_b9.hex_21.Thm_GlobalTheory_CompBC_isPullback_pF
-- name    : GlobalTheory.CompBC.isPullback_pF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:44:40.370485+00:00
-- url     : https://prove2.me/theorems/b9210862-4e35-57a9-a461-f57f4cb942a2
-- title:
--   Comp BC: is Pullback p F
-- statement:
--   The Comp BC construction uses the is Pullback p F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactificationChangePreservesAlgebraicValues.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactificationChangePreservesAlgebraicValues.lean#L104-L111

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_87.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComplexModelsComponentsIsometriesDegre
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_89.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldBaseChangePullbackStatement
import Definitions.hex_42.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValues
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompBC
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l}

theorem GlobalTheory.CompBC.isPullback_pF (hle : c.F ≤ c'.F) :
    IsPullback (pF Xo hle) (pullback.snd Xo.s (spMap (IntermediateField.inclusion c'.le).toRingHom))
      (strK (Xo := Xo) (c := c)) (spMap (incF c c' hle)) := by sorry
