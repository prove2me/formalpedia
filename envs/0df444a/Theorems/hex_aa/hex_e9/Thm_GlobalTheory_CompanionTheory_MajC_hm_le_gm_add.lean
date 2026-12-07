-- Prove2me | Theorems.hex_aa.hex_e9.Thm_GlobalTheory_CompanionTheory_MajC_hm_le_gm_add
-- name    : GlobalTheory.CompanionTheory.MajC.hm_le_gm_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:03.642451+00:00
-- url     : https://prove2.me/theorems/aae91c5a-66af-52b1-8f19-d734a69b83fb
-- title:
--   Maj C: hm le gm add
-- statement:
--   The Maj C construction uses the hm le gm add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeSumSwap.lean#L166-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeSumSwap.lean#L166-L185

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.hm_le_gm_add (ε β : ℝ) (m N : ℕ) (hε : 0 < ε) (hβ : 0 < β) (hm' : 2 * ε ≤ m)
    (hN : 2 * m ≤ N) (h : M22) : hm ε N β h ≤ gm ε β m h + gm ε β m (swp h) := by sorry
