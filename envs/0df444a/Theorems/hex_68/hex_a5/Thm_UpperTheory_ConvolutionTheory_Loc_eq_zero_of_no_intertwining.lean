-- Prove2me | Theorems.hex_68.hex_a5.Thm_UpperTheory_ConvolutionTheory_Loc_eq_zero_of_no_intertwining
-- name    : UpperTheory.ConvolutionTheory.Loc.eq_zero_of_no_intertwining
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:42.119128+00:00
-- url     : https://prove2.me/theorems/68a5c19f-9bc0-585f-a4c8-a01458e98c53
-- title:
--   Loc: eq zero of no intertwining
-- statement:
--   The Loc construction uses the eq zero of no intertwining property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/HoweAvg.lean#L71-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/HoweAvg.lean#L71-L118

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep MeasureTheory
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]

theorem UpperTheory.ConvolutionTheory.Loc.eq_zero_of_no_intertwining {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) (K N : Subgroup G)
    (hK : IsCompact (K : Set G)) (hK' : IsOpen (K : Set G))
    (hN : ∀ F : Finset G, (∀ u ∈ F, u ∈ N) → ∃ C : Subgroup G, IsCompact (C : Set G) ∧ C ≤ N ∧ ∀ u ∈ F, u ∈ C)
    (χ : G → ℂ) (hχ : Continuous χ) (hmul : ∀ a ∈ N, ∀ b ∈ N, χ (a * b) = χ a * χ b)
    (hint : ∀ u ∈ N, u ∉ K → ∃ k ∈ K, u * k * u⁻¹ ∈ K ∧ χ (u * k * u⁻¹) ≠ χ k)
    (v : V) (hv : ∀ k ∈ K, ρ k v = χ k • v)
    (hker : v ∈ Submodule.span ℂ {w | ∃ u ∈ N, ∃ x, w = ρ u x - χ u • x}) : v = 0 := by sorry
