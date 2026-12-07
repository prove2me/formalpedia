-- Prove2me | Theorems.hex_cc.hex_da.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_split_pri_mul
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.split_pri_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:28.822479+00:00
-- url     : https://prove2.me/theorems/ccdabb4e-e370-5688-adcb-0d3ba267c145
-- title:
--   Idele Domain: split pri mul
-- statement:
--   The Idele Domain construction uses the split pri mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L54-L62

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.split_pri_mul (w : InfinitePlace ℚ) (α : ℚˣ) (a : Jd) :
    (normOneSplitting w (pri α * a)).1 = (normOneSplitting w a).1 * diagonalToNormOne ℚ α := by sorry
