-- Prove2me | Theorems.hex_53.hex_7a.Thm_P2M_UpperTheory_Reformulated_B_Qh1_twist_general__d0de62f15633
-- name    : P2M_UpperTheory_Reformulated_B_Qh1_twist_general__d0de62f15633
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:43.724188+00:00
-- url     : https://prove2.me/theorems/537ac6e6-a7f5-583b-97f3-a58a4fc99cae
-- title:
--   P2 M Upper Theory Reformulated B Qh1 twist general  d0de62f15633: P2 M Upper Theory Reformulated B Qh1 twist general  d0de62f15633
-- statement:
--   The P2 M Upper Theory Reformulated B Qh1 twist general  d0de62f15633 construction uses the P2 M Upper Theory Reformulated B Qh1 twist general  d0de62f15633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapInvolutionEq.lean#L20-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapInvolutionEq.lean#L20-L64

import Mathlib
import Definitions.hex_09.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapInvolutionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qh1_twist_general__d0de62f15633.{u_1} :
    ∀ {G : Type u_1} [inst : Group G]
    [inst_1 : TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [inst_5 : MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G)
    [Countable ↥Γ] {F : Set G},
    MeasureTheory.IsFundamentalDomain (↥Γ) F μ →
      ∀ (θ : G →* G),
        Continuous (⇑θ : G → G) →
          (∀ (x : G), (θ : G → G) ((θ : G → G) x) = x) →
            (∀ γ ∈ Γ, (θ : G → G) γ ∈ Γ) →
              ∀ (f : G → ℂ),
                (∀ (γ : ↥Γ) (x : G), f ((↑γ : G) * x) = f x) →
                  MeasureTheory.Integrable f (μ.restrict F) →
                    MeasureTheory.Integrable (fun (x : G) ↦ f ((θ : G → G) x)) (μ.restrict F) ∧
                      ∫ (x : G) in F, f ((θ : G → G) x) ∂μ = ∫ (x : G) in F, f x ∂μ := by sorry

alias «UpperTheory».«Reformulated».«B».«Qh1».«twist_general».«» := P2M_UpperTheory_Reformulated_B_Qh1_twist_general__d0de62f15633
