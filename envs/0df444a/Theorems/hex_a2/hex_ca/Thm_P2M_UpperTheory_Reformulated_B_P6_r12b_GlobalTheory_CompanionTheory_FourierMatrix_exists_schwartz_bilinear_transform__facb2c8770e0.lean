-- Prove2me | Theorems.hex_a2.hex_ca.Thm_P2M_UpperTheory_Reformulated_B_P6_r12b_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_bilinear_transform__facb2c8770e0
-- name    : P2M_UpperTheory_Reformulated_B_P6_r12b_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_bilinear_transform__facb2c8770e0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:51.62052+00:00
-- url     : https://prove2.me/theorems/a2ca14bf-5701-5793-a55e-482001adcc45
-- title:
--   P2 M Upper Theory Reformulated B P6 r12b Global Theory Companion Theory Fourier Matrix exists schwartz bilinear transform  facb2c8770e0: P2 M Upper Theory Reformulated B P6 r12b Global Theory Companio
-- statement:
--   The P2 M Upper Theory Reformulated B P6 r12b Global Theory Companion Theory Fourier Matrix exists schwartz bilinear transform  facb2c8770e0 construction uses the P2 M Upper Theory Reformulated B P6 r12b Global Theory Companion Theory Fourier Matrix exists schwartz bilinear transform  facb2c8770e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/ExistsEquivInnerOfNondegenerate.lean#L58-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/ExistsEquivInnerOfNondegenerate.lean#L58-L91

import Mathlib
import Definitions.hex_28.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_ExistsEquivInnerOfNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r12b
open FourierTransform MeasureTheory Complex Real Module

theorem P2M_UpperTheory_Reformulated_B_P6_r12b_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_bilinear_transform__facb2c8770e0.{u_1} :
    ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [BorelSpace V] (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ (u : V), (∀ (v : V), DFunLike.coe (DFunLike.coe B u) v = OfNat.ofNat (nat_lit 0)) → u = OfNat.ofNat (nat_lit 0)) → ∀ (φ : SchwartzMap V ℂ), ∃ (ψ : SchwartzMap V ℂ), DFunLike.coe ψ = fun (u : V) ↦ ∫ (v : V), Complex.exp (OfNat.ofNat (nat_lit 2) * Complex.ofReal Real.pi * Complex.I * Complex.ofReal (DFunLike.coe (DFunLike.coe B u) v)) * DFunLike.coe φ v ∂μ := by sorry

alias «UpperTheory».«Reformulated».«B».«P6».«r12b».«GlobalTheory».«CompanionTheory».«FourierMatrix».«exists_schwartz_bilinear_transform».«» := P2M_UpperTheory_Reformulated_B_P6_r12b_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_bilinear_transform__facb2c8770e0
