-- Prove2me | Theorems.hex_99.hex_7d.Thm_GlobalTheory_GKExt_kset_sub
-- name    : GlobalTheory.GKExt.kset_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:45.641051+00:00
-- url     : https://prove2.me/theorems/997d8ec0-210a-583e-af53-92c2c8bc35c1
-- title:
--   GKExt: kset sub
-- statement:
--   The GKExt construction uses the kset sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GKModuleMapCuspFormsExtendsMultiplicitySpace.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GKModuleMapCuspFormsExtendsMultiplicitySpace.lean#L19-L24

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonLevelGrowthExponentGKMapStatement
import Definitions.hex_00.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlacePointCommuteOfNePlaceStatement
import Definitions.hex_80.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearGKMapExtendsToSmoothVectorsStatement
import Definitions.hex_b2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachMultMapEquivariantSobolevContinuStatement
import Definitions.hex_08.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicFormMultMapValueStatement
import Definitions.hex_cb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKMapExtensionLevelCharacterCovariantStatement
import Definitions.hex_ac.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKModuleMapCuspFormsExtendsMultiplicitySpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GKExt

theorem GlobalTheory.GKExt.kset_sub {n : ℕ} {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.REAL.Kset ε) :
    g ∈ Formalism.MainNotions.S.UJset ε := by sorry
