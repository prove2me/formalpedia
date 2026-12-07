-- Prove2me | Theorems.hex_6d.hex_71.Thm_GlobalTheory_CompanionTheory_RSZeta_lintegral_lowS_succ
-- name    : GlobalTheory.CompanionTheory.RSZeta.lintegral_lowS_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:14.375378+00:00
-- url     : https://prove2.me/theorems/6d71dfc8-9240-5959-b92e-731486300e96
-- title:
--   RSZeta: lintegral low S succ
-- statement:
--   The RSZeta construction uses the lintegral low S succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L99-L105

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.lintegral_lowS_succ {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd} {H : G2 → ℂ}
    (hG : Ad3.R.G1a) (h0 : Set0 μ 𝓕 mK 𝓓) (hH : Aut H) (σ : ℝ) {z : Jd} (hz : md z ^ 2 = 1 / 2) (n : ℕ) :
    ∫⁻ g in 𝓕, lowS H σ (n + 1) g ∂μ = ENNReal.ofReal ((1 / 2 : ℝ) ^ σ) * ∫⁻ g in 𝓕, lowS H σ n g ∂μ := by sorry
