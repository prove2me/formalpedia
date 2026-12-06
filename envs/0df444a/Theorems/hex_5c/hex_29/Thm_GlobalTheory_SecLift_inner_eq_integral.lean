-- Prove2me | Theorems.hex_5c.hex_29.Thm_GlobalTheory_SecLift_inner_eq_integral
-- name    : GlobalTheory.SecLift.inner_eq_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:36.923394+00:00
-- url     : https://prove2.me/theorems/5c295cd3-86df-5bb3-b5bc-bb69d9ac96c4
-- title:
--   Sec Lift: inner eq integral
-- statement:
--   The Sec Lift construction uses the inner eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L75-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L75-L114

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
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)

theorem GlobalTheory.SecLift.inner_eq_integral {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H →ₗ[ℂ] MMap M) (d : ℂ)
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (hip : ∀ x y, inner ℂ x y = d * ipM M μ 𝓕 (e x) (e y)) (v : M.Vec)
    (hv : ∀ τ, ‖(v τ : M.H τ)‖ = 1) (x y : H) :
    IntegrableOn (fun g => star (e x v g) * e y v g) 𝓕 μ ∧ inner ℂ x y = d * ∫ g in 𝓕, star (e x v g) * e y v g ∂μ := by sorry
