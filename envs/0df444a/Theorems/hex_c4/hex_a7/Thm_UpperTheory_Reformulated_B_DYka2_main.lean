-- Prove2me | Theorems.hex_c4.hex_a7.Thm_UpperTheory_Reformulated_B_DYka2_main
-- name    : UpperTheory.Reformulated.B.DYka2.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:25.305626+00:00
-- url     : https://prove2.me/theorems/c4a7c534-f6d3-43da-949b-4f3f63e34bb2
-- title:
--   DYka2: main
-- statement:
--   The DYka2 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsSmooth.lean#L12-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsSmooth.lean#L12-L104

import Mathlib
import Definitions.hex_14.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DYka2.main :
    ∀ {Γ V W : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ] [IsTopologicalGroup Γ] [inst_3 : AddCommGroup V]
      [inst_4 : _root_.Module ℂ V] [inst_5 : AddCommGroup W] [inst_6 : _root_.Module ℂ W] {ρ : Representation ℂ Γ V}
      {σ : Representation ℂ Γ W},
      UpperTheory.Reformulated.B.DYka2.IsSmooth ρ →
        ∀ (f : ρ.IntertwiningMap σ) {L : Subgroup Γ},
          IsCompact (↑L : Set Γ) →
            ∀ (χ : Γ → ℂ) (u : V),
              (f : V → W) u ≠ (0 : W) →
                (∀ g ∈ L, ((σ : Γ → W →ₗ[ℂ] W) g : W → W) ((f : V → W) u) = χ g • (f : V → W) u) →
                  ∃ (v : V), v ≠ (0 : V) ∧ ∀ g ∈ L, ((ρ : Γ → V →ₗ[ℂ] V) g : V → V) v = χ g • v := by sorry
