-- Prove2me | Theorems.hex_98.hex_68.Thm_GlobalTheory_T_gaussIntegral_normForm_scaled_eq_sign_abs_inv
-- name    : GlobalTheory.T.gaussIntegral_normForm_scaled_eq_sign_abs_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:48.279726+00:00
-- url     : https://prove2.me/theorems/98688031-f7ba-58aa-8767-f0251ef9ea1b
-- title:
--   T: gauss Integral norm Form scaled eq sign abs inv
-- statement:
--   The T construction uses the gauss Integral norm Form scaled eq sign abs inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralNormFormScaledEqSignAbsInvStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralNormFormScaledEqSignAbsInvStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormScaledEqSignAbsInv
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_f9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormScaledEqSignAbsInvStatement
import Theorems.hex_e3.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussIntegral_normForm_scaled_eq_sign_abs_inv : ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (E : Type) [Field E] [Algebra F E] [TopologicalSpace E] [IsModuleTopology F E] (c : E →ₐ[F] E) (δ : E) (hE : IsQuad c δ) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (_ : ∀ t, ‖ψ t‖ = 1) (_ : ψ ≠ 1) [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure], ∃ g : ℂ, ∀ t : Fˣ, HasGauss μ (fun z => ψ ((t : F) * Algebra.norm F z)) (g * (sgn E t * ((nabs F t)⁻¹ : ℝ))) := by sorry
