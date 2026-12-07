-- Prove2me | Theorems.hex_55.hex_c5.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_lintegral_fundD_lt_top
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.lintegral_fundD_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:27.345334+00:00
-- url     : https://prove2.me/theorems/55c51c37-e898-52e2-9c69-f510c93d92db
-- title:
--   Idele Domain: lintegral fund D lt top
-- statement:
--   The Idele Domain construction uses the lintegral fund D lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L73-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L73-L95

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_53.hex_76.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureQuotient
import Definitions.hex_fc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainDescription
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
open Ad3.R

theorem GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.lintegral_fundD_lt_top (w : InfinitePlace ℚ) (τ : ℝ) (M : ℕ) (h0 : 0 < τ) (h1 : τ < M) :
    ∫⁻ a in fundD w, ENNReal.ofReal (min 1 (md a)⁻¹ ^ M * md a ^ τ) ∂ideleMeasure ℚ < ∞ := by sorry
