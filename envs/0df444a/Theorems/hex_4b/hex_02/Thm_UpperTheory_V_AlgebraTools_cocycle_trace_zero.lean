-- Prove2me | Theorems.hex_4b.hex_02.Thm_UpperTheory_V_AlgebraTools_cocycle_trace_zero
-- name    : UpperTheory.V.AlgebraTools.cocycle_trace_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:10.217107+00:00
-- url     : https://prove2.me/theorems/4b02a99d-16c2-4af0-a229-ac468cf3002a
-- title:
--   Algebra Tools: cocycle trace zero
-- statement:
--   The Algebra Tools construction uses the cocycle trace zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CocycleTraceZero.lean#L6-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CocycleTraceZero.lean#L6-L93

import Mathlib
import Definitions.hex_40.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DerInner
import Definitions.hex_d7.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CocycleTraceZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.cocycle_trace_zero :
    ∀ {K G : Type} [CommRing K] [Group G] {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → Type) [∀ s, Fintype (d s)] [∀ s, DecidableEq (d s)] [∀ s, Nonempty (d s)] (r : G →* (∀ s, Matrix (d s) (d s) K)) (φ : G → ∀ s, Matrix (d s) (d s) K), Submodule.span K (Set.range r) = ⊤ → (∀ g h, φ (g * h) = φ g + r g * φ h * r g⁻¹) → (∀ g, ∑ s, ((φ g * r g) s).trace = 0) → ∃ Y, ∀ g, φ g = Y - r g * Y * r g⁻¹ := by sorry
