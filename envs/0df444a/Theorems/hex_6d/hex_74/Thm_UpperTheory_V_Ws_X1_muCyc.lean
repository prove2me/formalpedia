-- Prove2me | Theorems.hex_6d.hex_74.Thm_UpperTheory_V_Ws_X1_muCyc
-- name    : UpperTheory.V.Ws.X1.muCyc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:54.240491+00:00
-- url     : https://prove2.me/theorems/6d7419b6-44f7-52eb-bb9b-b2d742b40ebd
-- title:
--   X1: mu Cyc
-- statement:
--   The X1 construction uses the mu Cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/GenOfMax.lean#L82-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/GenOfMax.lean#L82-L137

import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_49.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_GenOfMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.X1.muCyc :
    ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (l : ℕ) [Fact l.Prime] (H : Subgroup Γ), IsClosed (H : Set Γ) → (∀ s ∈ H, ∀ t ∈ H, s ^ l ∈ (⁅H, H⁆ : Subgroup Γ).topologicalClosure → t ^ l ∈ (⁅H, H⁆ : Subgroup Γ).topologicalClosure → s ∉ (⁅H, H⁆ : Subgroup Γ).topologicalClosure → ∃ n : ℕ, t * (s ^ n)⁻¹ ∈ (⁅H, H⁆ : Subgroup Γ).topologicalClosure) → ∃ ζ, MuGen H (muOf l H) ζ := by sorry
