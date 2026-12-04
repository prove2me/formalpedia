-- Prove2me | Theorems.hex_55.hex_28.Thm_GlobalTheory_PlaneSU_tensor_decomp
-- name    : GlobalTheory.PlaneSU.tensor_decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:30.875621+00:00
-- url     : https://prove2.me/theorems/5528943e-9a2c-5907-97e0-49a9952fd862
-- title:
--   Plane SU: tensor decomp
-- statement:
--   The Plane SU construction uses the tensor decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuaternionMatrixEqOfUnitaryDetOne.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuaternionMatrixEqOfUnitaryDetOne.lean#L14-L21

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_69.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuaternionMatrixEqOfUnitaryDetOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.PlaneSU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]

theorem GlobalTheory.PlaneSU.tensor_decomp (b : Module.Basis (Fin 2) F E) (hb0 : b 0 = 1) (z : R ⊗[F] E) :
    ∃ r₀ r₁ : R, z = algebraMap R (R ⊗[F] E) r₀ + algebraMap R (R ⊗[F] E) r₁ * ((1 : R) ⊗ₜ[F] b 1) := by sorry
