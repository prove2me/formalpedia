-- Prove2me | Theorems.hex_a6.hex_c2.Thm_GlobalTheory_UnitriSection_hE_symm
-- name    : GlobalTheory.UnitriSection.hE_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:18:01.933023+00:00
-- url     : https://prove2.me/theorems/a6c2478b-4833-55a6-9170-a5b603556f6b
-- title:
--   Unitri Section: h E symm
-- statement:
--   The Unitri Section construction uses the h E symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L134-L136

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
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}

theorem GlobalTheory.UnitriSection.hE_symm (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (x y : Fin n → E) :
    σ (hE σ J x y) = hE σ J y x := by sorry
