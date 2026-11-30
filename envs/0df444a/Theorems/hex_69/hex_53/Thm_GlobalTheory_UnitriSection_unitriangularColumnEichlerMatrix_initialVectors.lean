-- Prove2me | Theorems.hex_69.hex_53.Thm_GlobalTheory_UnitriSection_unitriangularColumnEichlerMatrix_initialVectors
-- name    : GlobalTheory.UnitriSection.unitriangularColumnEichlerMatrix_initialVectors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:18:17.381892+00:00
-- url     : https://prove2.me/theorems/69534a05-110f-577f-8a9a-1682ec8185e5
-- title:
--   Unitri Section: unitriangular Column Eichler Matrix initial Vectors
-- statement:
--   The Unitri Section construction uses the unitriangular Column Eichler Matrix initial Vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L262-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L262-L268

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
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)

theorem GlobalTheory.UnitriSection.unitriangularColumnEichlerMatrix_initialVectors (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (b c : Fin (r + 1)) :
    Mb R σ J P T x b *ᵥ ratV (F := F) R (F0 P c) =
      ratV (F := F) R (F0 P c) + (if c = b then yv R P x b else 0) := by sorry
