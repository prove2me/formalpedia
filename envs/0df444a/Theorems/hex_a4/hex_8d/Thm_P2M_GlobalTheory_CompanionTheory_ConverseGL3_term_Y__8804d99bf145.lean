-- Prove2me | Theorems.hex_a4.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_ConverseGL3_term_Y__8804d99bf145
-- name    : P2M_GlobalTheory_CompanionTheory_ConverseGL3_term_Y__8804d99bf145
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:09.47874+00:00
-- url     : https://prove2.me/theorems/a48d760d-1819-589a-9c15-2bf3227ff67d
-- title:
--   P2 M Global Theory Companion Theory Converse GL3 term Y  8804d99bf145: P2 M Global Theory Companion Theory Converse GL3 term Y  8804d99bf145
-- statement:
--   The P2 M Global Theory Companion Theory Converse GL3 term Y  8804d99bf145 construction uses the P2 M Global Theory Companion Theory Converse GL3 term Y  8804d99bf145 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L138-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L138-L174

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

theorem P2M_GlobalTheory_CompanionTheory_ConverseGL3_term_Y__8804d99bf145 {W : G3 → ℂ} (hc : Continuous W)
    (hpsi : ∀ x y z g, W (uni x y z * g) = (adelicChar ℚ (x + z) : ℂ) * W g)
    (γ : GL (Fin 2) ℚ) (g : G3) :
    ∫ y in vecDomain ℚ (Fin 2), W (dia (e1 γ) * (lowM (y 0) * uni 0 0 (y 1) * g))
      ∂vecMeasure ℚ (Fin 2) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«ConverseGL3».«term_Y'» := P2M_GlobalTheory_CompanionTheory_ConverseGL3_term_Y__8804d99bf145
