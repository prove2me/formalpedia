-- Prove2me | Theorems.hex_97.hex_f8.Thm_GlobalTheory_PlaceIso_denseRange_algebraMap_completion
-- name    : GlobalTheory.PlaceIso.denseRange_algebraMap_completion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:36:49.960869+00:00
-- url     : https://prove2.me/theorems/97f870d9-82ea-5aef-981b-a2b88c0f7099
-- title:
--   Place Iso: dense Range algebra Map completion
-- statement:
--   The Place Iso construction uses the dense Range algebra Map completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicPlaces.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicPlaces.lean#L16-L25

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_0a.hex_d7.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Anisotropic
import Definitions.hex_5f.hex_29.Def_GroundTheory_GlobalFields_IdeleGroups_UnitBound
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianRealStatement
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactSpecialUnitarySupportedAtPlacesStatement
import Definitions.hex_01.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalVectorIsotropicNondegeneratePlanesStatement
import Definitions.hex_d2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormSolutionAdelicFromArchimedeanStatement
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdelicNormEqOfLocalNormEqStatement
import Definitions.hex_2f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaceIso

theorem GlobalTheory.PlaceIso.denseRange_algebraMap_completion : ∀ (F : Type) [Field F] [NumberField F] (w : InfinitePlace F), DenseRange (algebraMap F w.Completion) := by sorry
