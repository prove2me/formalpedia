-- Prove2me | Theorems.hex_94.hex_25.Thm_GlobalTheory_SW_KernSym_apolar_norm_pos
-- name    : GlobalTheory.SW.KernSym.apolar_norm_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:45.002025+00:00
-- url     : https://prove2.me/theorems/9425de38-f274-5ddc-8898-3cec0be98ac5
-- title:
--   Kern Sym: apolar norm pos
-- statement:
--   The Kern Sym construction uses the apolar norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivEqSumList.lean#L178-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivEqSumList.lean#L178-L185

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

theorem GlobalTheory.SW.KernSym.apolar_norm_pos [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P ≠ 0) {t : σ → ℝ}
    (ht : ∀ s, 0 < t s) :
    0 < ∑ m ∈ P.support, ((∏ s, (m s).factorial : ℕ) : ℝ) * (∏ s, t s ^ m s) *
        Complex.normSq (P.coeff m) := by sorry
