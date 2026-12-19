-- Prove2me | Theorems.hex_bb.hex_40.Thm_GlobalTheory_USep_Alg_zpow_sum_units
-- name    : GlobalTheory.USep.Alg.zpow_sum_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T11:47:04.511439+00:00
-- url     : https://prove2.me/theorems/bb40430b-82e5-560b-ae7d-5fe43cc98a9c
-- title:
--   Alg: zpow sum units
-- statement:
--   The Alg construction uses the zpow sum units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparationNormalizedBlowupUnitaryCompactificatio.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparationNormalizedBlowupUnitaryCompactificatio.lean#L76-L81

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_25.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryFourierSystemTraitsFamilyStatement
import Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedBlowupFiniteNormalCoverStatement
import Definitions.hex_4a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealAlongMonomialFamilyEqSpanMonomialStatement
import Definitions.hex_31.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproximatingElementsNormalCoverUnitaryStatement
import Definitions.hex_95.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartDescendsOfThetaTermsRatiosStatement
import Definitions.hex_13.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendsAbelianPartOfIsPullDegStatement
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsInCoordinatesFromBasePullDegStatement
import Definitions.hex_c8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermCoefficientSqEqMonomialSubfieldStatement
import Definitions.hex_3c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareApproxValuesAtPointOfElementsStatement
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModule
import Definitions.hex_b5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingTupleSmoothConeCmFieldStatement
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_23.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparationNormalizedBlowupUnitaryCompactificatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.Alg

theorem GlobalTheory.USep.Alg.zpow_sum_units {G ι : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by sorry
