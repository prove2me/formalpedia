-- Prove2me | Theorems.hex_c4.hex_09.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_existsUnique_pri_mul_mem
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.existsUnique_pri_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:17.872373+00:00
-- url     : https://prove2.me/theorems/c409622f-e3aa-584b-af56-d396e824c1cd
-- title:
--   Idele Domain: exists Unique pri mul mem
-- statement:
--   The Idele Domain construction uses the exists Unique pri mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L64-L71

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.existsUnique_pri_mul_mem (w : InfinitePlace ℚ) (a : Jd) :
    ∃! α : ℚˣ, pri α * a ∈ fundD w := by sorry
