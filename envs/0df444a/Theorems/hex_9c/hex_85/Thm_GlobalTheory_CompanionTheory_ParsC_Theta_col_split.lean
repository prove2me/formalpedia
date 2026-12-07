-- Prove2me | Theorems.hex_9c.hex_85.Thm_GlobalTheory_CompanionTheory_ParsC_Theta_col_split
-- name    : GlobalTheory.CompanionTheory.ParsC.Theta.col_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:32.273748+00:00
-- url     : https://prove2.me/theorems/9c85f3e6-7fe2-5e08-b1dc-a15798d873ca
-- title:
--   Theta: col split
-- statement:
--   The Theta construction uses the col split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L25-L29

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeColRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.Theta

theorem GlobalTheory.CompanionTheory.ParsC.Theta.col_split (κ : M22) (y : V2) (q : V2) : (col κ y, q) = L y + (col κ 0, q) := by sorry
