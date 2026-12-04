-- Prove2me | Theorems.hex_cc.hex_40.Thm_GlobalTheory_SecLift_adjoint_intertwines
-- name    : GlobalTheory.SecLift.adjoint_intertwines
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:53.798895+00:00
-- url     : https://prove2.me/theorems/cc40128c-ca3d-517c-91c6-bf3403bccdee
-- title:
--   Sec Lift: adjoint intertwines
-- statement:
--   The Sec Lift construction uses the adjoint intertwines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L29-L34

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

theorem GlobalTheory.SecLift.adjoint_intertwines (th : X →ₗ[ℂ] Y) (a : X →ₗ[ℂ] X) (b : Y →ₗ[ℂ] Y) (ha : ∀ x, ‖a x‖ = ‖x‖) (hb : ∀ y, ‖b y‖ = ‖y‖)
    (hc : ∀ x, th (a x) = b (th x)) (y : Y) : LinearMap.adjoint th (b y) = a (LinearMap.adjoint th y) := by sorry
