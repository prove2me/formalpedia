-- Prove2me | Theorems.hex_58.hex_3a.Thm_GlobalTheory_CompanionTheory_JSInfStep_pInf_sInf
-- name    : GlobalTheory.CompanionTheory.JSInfStep.pInf_sInf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:55:07.690628+00:00
-- url     : https://prove2.me/theorems/583a304a-c456-5c90-8414-c2e47aabf33b
-- title:
--   JSInf Step: p Inf s Inf
-- statement:
--   The JSInf Step construction uses the p Inf s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSInf.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSInf.lean#L28-L28

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSInfStep
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.JSInfStep.pInf_sInf (x : Cinf E) : pInf E (sInf E x) = x := by sorry
