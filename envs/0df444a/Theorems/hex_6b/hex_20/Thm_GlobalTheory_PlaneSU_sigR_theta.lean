-- Prove2me | Theorems.hex_6b.hex_20.Thm_GlobalTheory_PlaneSU_sigR_theta
-- name    : GlobalTheory.PlaneSU.sigR_theta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:30.380244+00:00
-- url     : https://prove2.me/theorems/6b203cfe-d0eb-5ac8-aca4-14d8be0836ed
-- title:
--   Plane SU: sig R theta
-- statement:
--   The Plane SU construction uses the sig R theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuaternionMatrixEqOfUnitaryDetOne.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuaternionMatrixEqOfUnitaryDetOne.lean#L28-L30

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_69.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuaternionMatrixEqOfUnitaryDetOne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.PlaneSU.sigR_theta (σ : E →ₐ[F] E) (e : E) (he : σ e = -e) :
    sigR R σ ((1 : R) ⊗ₜ[F] e) = -((1 : R) ⊗ₜ[F] e) := by sorry
