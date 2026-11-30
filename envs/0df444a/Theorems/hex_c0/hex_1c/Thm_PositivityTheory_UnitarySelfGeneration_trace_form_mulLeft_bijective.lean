-- Prove2me | Theorems.hex_c0.hex_1c.Thm_PositivityTheory_UnitarySelfGeneration_trace_form_mulLeft_bijective
-- name    : PositivityTheory.UnitarySelfGeneration.trace_form_mulLeft_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:46.649219+00:00
-- url     : https://prove2.me/theorems/c01cba18-5fdc-4b52-a72e-7b6a383f84c9
-- title:
--   Unitary Self Generation: trace form mul Left bijective
-- statement:
--   The Unitary Self Generation construction uses the trace form mul Left bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGLam.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGLam.lean#L7-L34

import Mathlib
import Definitions.hex_6d.hex_aa.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGXi
import Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGLam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.trace_form_mulLeft_bijective (B Z : Type) [CommRing B] [Module.Finite ℤ B] [Module.Free ℤ B] [CommRing Z]
    (l : B →ₗ[ℤ] ℤ) (h : ∀ f : B →ₗ[ℤ] ℤ, ∃ (m : ℤ) (b : B), IsUnit (m : Z) ∧ ∀ a, m * f a = l (b * a))
    (L : Z ⊗[ℤ] B →ₗ[Z] Z) (hL : ∀ z a, L (z ⊗ₜ a) = z * l a) :
    Function.Bijective (fun r : Z ⊗[ℤ] B => L.comp (LinearMap.mulLeft Z r)) := by sorry
