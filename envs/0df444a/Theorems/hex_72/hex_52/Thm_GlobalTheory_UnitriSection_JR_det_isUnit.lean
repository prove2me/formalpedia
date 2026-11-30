-- Prove2me | Theorems.hex_72.hex_52.Thm_GlobalTheory_UnitriSection_JR_det_isUnit
-- name    : GlobalTheory.UnitriSection.JR_det_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:51:10.153644+00:00
-- url     : https://prove2.me/theorems/7252c19d-c3f9-4689-bb74-75fa8cd082f1
-- title:
--   Unitri Section: JR det is Unit
-- statement:
--   The Unitri Section construction uses the JR det is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L331-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L331-L336

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.UnitriSection.JR_det_isUnit (hJ : IsHermND σ J) : IsUnit (JR (F := F) R J).det := by sorry
