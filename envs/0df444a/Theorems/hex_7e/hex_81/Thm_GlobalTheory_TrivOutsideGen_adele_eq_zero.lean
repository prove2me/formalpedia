-- Prove2me | Theorems.hex_7e.hex_81.Thm_GlobalTheory_TrivOutsideGen_adele_eq_zero
-- name    : GlobalTheory.TrivOutsideGen.adele_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:45:36.366484+00:00
-- url     : https://prove2.me/theorems/7e81ed9f-849b-5dfa-9bff-50a41189bbfa
-- title:
--   Triv Outside Gen: adele eq zero
-- statement:
--   The Triv Outside Gen construction uses the adele eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSubgroupOfTrivOutsideOfLocalPoints.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSubgroupOfTrivOutsideOfLocalPoints.lean#L35-L50

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagUniformiserConjTransposeInvMemUpperParahoric
import Definitions.hex_b0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoPreservesValuation
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_d8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSubgroupOfTrivOutsideOfLocalPoints
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TrivOutsideGen
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.TrivOutsideGen.adele_eq_zero (z : AL L) (hz : ∀ w, compAt L w z = 0) : z = 0 := by sorry
