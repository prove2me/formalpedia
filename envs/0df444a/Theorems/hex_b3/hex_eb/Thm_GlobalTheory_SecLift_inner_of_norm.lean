-- Prove2me | Theorems.hex_b3.hex_eb.Thm_GlobalTheory_SecLift_inner_of_norm
-- name    : GlobalTheory.SecLift.inner_of_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:16:00.730969+00:00
-- url     : https://prove2.me/theorems/b3eb0e3a-e6fc-5fc5-a069-528a064aa1f0
-- title:
--   Sec Lift: inner of norm
-- statement:
--   The Sec Lift construction uses the inner of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L26-L27

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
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
omit [FiniteDimensional ℂ X]

theorem GlobalTheory.SecLift.inner_of_norm (a : X →ₗ[ℂ] X) (ha : ∀ x, ‖a x‖ = ‖x‖) (x x' : X) : ⟪a x, a x'⟫_ℂ = ⟪x, x'⟫_ℂ := by sorry
