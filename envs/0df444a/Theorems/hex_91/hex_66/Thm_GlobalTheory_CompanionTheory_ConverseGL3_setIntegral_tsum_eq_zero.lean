-- Prove2me | Theorems.hex_91.hex_66.Thm_GlobalTheory_CompanionTheory_ConverseGL3_setIntegral_tsum_eq_zero
-- name    : GlobalTheory.CompanionTheory.ConverseGL3.setIntegral_tsum_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:42.460939+00:00
-- url     : https://prove2.me/theorems/9166d5e8-8920-59c6-b935-5aa64682d40d
-- title:
--   Converse GL3: set Integral tsum eq zero
-- statement:
--   The Converse GL3 construction uses the set Integral tsum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L48-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L48-L67

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_bc.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3
local notation "A" => algebraMap ℚ 𝔸[ℚ]
attribute [local instance] GlobalTheory.CompanionTheory.ConverseGL3.countable_GL2

theorem GlobalTheory.CompanionTheory.ConverseGL3.setIntegral_tsum_eq_zero {ι : Type*} [Fintype ι] {F : NQ → (ι → 𝔸[ℚ]) → ℂ}
    (hc : ∀ q, Continuous (F q)) {b : NQ → ℝ} (hb : Summable b)
    (hbd : ∀ q y, y ∈ vecDomain ℚ ι → ‖F q y‖ ≤ b q)
    (h0 : ∀ q, ∫ y in vecDomain ℚ ι, F q y ∂vecMeasure ℚ ι = 0) :
    ∫ y in vecDomain ℚ ι, ∑' q, F q y ∂vecMeasure ℚ ι = 0 := by sorry
