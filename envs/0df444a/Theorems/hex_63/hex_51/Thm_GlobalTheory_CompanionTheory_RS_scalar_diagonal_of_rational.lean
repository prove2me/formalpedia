-- Prove2me | Theorems.hex_63.hex_51.Thm_GlobalTheory_CompanionTheory_RS_scalar_diagonal_of_rational
-- name    : GlobalTheory.CompanionTheory.RS.scalar_diagonal_of_rational
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:43.289017+00:00
-- url     : https://prove2.me/theorems/63513e3f-8f68-5544-9eb9-ac7c69132d68
-- title:
--   RS: scalar diagonal of rational
-- statement:
--   The RS construction uses the scalar diagonal of rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L145-L151

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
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
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RS.scalar_diagonal_of_rational (d : ℚˣ) :
    dg2 (IdeleGroup.diagonal ℚ d) (IdeleGroup.diagonal ℚ d) = dia2 (dg2 d d) := by sorry
