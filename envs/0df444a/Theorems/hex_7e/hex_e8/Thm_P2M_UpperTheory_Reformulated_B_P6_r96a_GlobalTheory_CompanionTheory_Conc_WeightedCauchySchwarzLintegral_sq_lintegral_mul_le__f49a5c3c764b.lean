-- Prove2me | Theorems.hex_7e.hex_e8.Thm_P2M_UpperTheory_Reformulated_B_P6_r96a_GlobalTheory_CompanionTheory_Conc_WeightedCauchySchwarzLintegral_sq_lintegral_mul_le__f49a5c3c764b
-- name    : P2M_UpperTheory_Reformulated_B_P6_r96a_GlobalTheory_CompanionTheory_Conc_WeightedCauchySchwarzLintegral_sq_lintegral_mul_le__f49a5c3c764b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:34.866646+00:00
-- url     : https://prove2.me/theorems/7ee89a39-e2d3-5ee5-8939-24228b3ce883
-- title:
--   P2 M Upper Theory Reformulated B P6 r96a Global Theory Companion Theory Conc Weighted Cauchy Schwarz Lintegral sq lintegral mul le  f49a5c3c764b: P2 M Upper Theory Reformulated B P6 r96a Global Theory
-- statement:
--   The P2 M Upper Theory Reformulated B P6 r96a Global Theory Companion Theory Conc Weighted Cauchy Schwarz Lintegral sq lintegral mul le  f49a5c3c764b construction uses the P2 M Upper Theory Reformulated B P6 r96a Global Theory Companion Theory Conc Weighted Cauchy Schwarz Lintegral sq lintegral mul le  f49a5c3c764b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L18-L47

import Mathlib
import Definitions.hex_d1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EnnrealRpowTwoEqSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r96a
open scoped MeasureTheory ENNReal LE HPow NPow Monoid Semiring CommSemiring HMul Distrib OfNat

theorem P2M_UpperTheory_Reformulated_B_P6_r96a_GlobalTheory_CompanionTheory_Conc_WeightedCauchySchwarzLintegral_sq_lintegral_mul_le__f49a5c3c764b.{u_1} :
    ∀ {X : Type u_1} [inst_h0 : MeasurableSpace X] (ν : MeasureTheory.Measure X) {a b : X → ENNReal}, Measurable a → Measurable b → HPow.hPow (β := ℕ) (∫⁻ (w : X), a w * b w ∂ν) (OfNat.ofNat (nat_lit 2)) ≤ (∫⁻ (w : X), a w ∂ν) * ∫⁻ (w : X), a w * HPow.hPow (β := ℕ) (b w) (OfNat.ofNat (nat_lit 2)) ∂ν := by sorry

alias «UpperTheory».«Reformulated».«B».«P6».«r96a».«GlobalTheory».«CompanionTheory».«Conc».«WeightedCauchySchwarzLintegral».«sq_lintegral_mul_le».«» := P2M_UpperTheory_Reformulated_B_P6_r96a_GlobalTheory_CompanionTheory_Conc_WeightedCauchySchwarzLintegral_sq_lintegral_mul_le__f49a5c3c764b
