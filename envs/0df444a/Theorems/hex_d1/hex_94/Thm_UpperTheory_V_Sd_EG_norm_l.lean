-- Prove2me | Theorems.hex_d1.hex_94.Thm_UpperTheory_V_Sd_EG_norm_l
-- name    : UpperTheory.V.Sd.EG.norm_l
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:57:09.449544+00:00
-- url     : https://prove2.me/theorems/d194deed-65d7-5819-af3a-0d53ae9d7683
-- title:
--   EG: norm l
-- statement:
--   The EG construction uses the norm l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ClosedHeckeCosets/IsClosedSmall.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ClosedHeckeCosets/IsClosedSmall.lean#L31-L34

import Definitions.hex_6c.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_HeckeIdealEnd
import Definitions.hex_94.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Adelise
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_RealExistenceFromPublished
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_d2.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PrimRam
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_IsClosedSmall
import Theorems.hex_d4.hex_18.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_norm_l
import Theorems.hex_bf.hex_8f.Thm_GlobalTheory_CycTrace_norm_l
import Theorems.hex_c0.hex_cb.Thm_GlobalTheory_GaussExt_norm_l
import Theorems.hex_8b.hex_3d.Thm_GlobalTheory_IntRestBall_norm_l
import Theorems.hex_5c.hex_95.Thm_GlobalTheory_MemLoc_GaussDefinite_norm_l
import Theorems.hex_26.hex_85.Thm_GlobalTheory_UnramValue_norm_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Published
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.EG
variable {l : ℕ} [hl : Fact l.Prime]

theorem UpperTheory.V.Sd.EG.norm_l : ‖(l : Qbar l)‖ < 1 := by sorry
