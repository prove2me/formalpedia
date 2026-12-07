-- Prove2me | Theorems.hex_5f.hex_bf.Thm_GlobalTheory_CompanionTheory_RSGlobal_setup_of_ideleDomain
-- name    : GlobalTheory.CompanionTheory.RSGlobal.setup_of_ideleDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:14.505495+00:00
-- url     : https://prove2.me/theorems/5fbf5f62-807f-5bfb-a92f-1d6aaaa3096c
-- title:
--   RSGlobal: setup of idele Domain
-- statement:
--   The RSGlobal construction uses the setup of idele Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainInvarianceOfDescription.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainInvarianceOfDescription.lean#L105-L114

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_01.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology Set
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSGlobal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.RSGlobal.setup_of_ideleDomain : Ad3.R.D0 → Ad3.R.G0 := by sorry
