-- Prove2me | Theorems.hex_58.hex_74.Thm_GlobalTheory_SW_KernSym_polyDeriv_exp
-- name    : GlobalTheory.SW.KernSym.polyDeriv_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:11.391189+00:00
-- url     : https://prove2.me/theorems/5874cac4-d575-5a26-b1d1-06e01c867918
-- title:
--   Kern Sym: poly Deriv exp
-- statement:
--   The Kern Sym construction uses the poly Deriv exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivEqSumList.lean#L111-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivEqSumList.lean#L111-L125

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
variable {σ W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.SW.KernSym.polyDeriv_exp (Q : MvPolynomial σ ℂ) (u : σ → W) (ℓ : W →L[ℂ] ℂ) (C : ℂ) :
    polyDeriv Q u (fun w => C * Complex.exp (ℓ w)) 0 =
      C * MvPolynomial.eval (fun s => ℓ (u s)) Q := by sorry
