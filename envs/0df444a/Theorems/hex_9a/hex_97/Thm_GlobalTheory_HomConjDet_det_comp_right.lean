-- Prove2me | Theorems.hex_9a.hex_97.Thm_GlobalTheory_HomConjDet_det_comp_right
-- name    : GlobalTheory.HomConjDet.det_comp_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:01:44.895135+00:00
-- url     : https://prove2.me/theorems/9a979aaf-e135-5769-a3a8-35f62c161ed8
-- title:
--   Hom Conj Det: det comp right
-- statement:
--   The Hom Conj Det construction uses the det comp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetConjOnMatricesKillingIntoSubspace.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetConjOnMatricesKillingIntoSubspace.lean#L35-L45

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.HomConjDet
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ U] [Module.Finite ℂ V]

theorem GlobalTheory.HomConjDet.det_comp_right (β : U →ₗ[ℂ] U) :
    LinearMap.det (LinearMap.lcomp ℂ V β) = LinearMap.det β ^ Module.finrank ℂ V := by sorry
