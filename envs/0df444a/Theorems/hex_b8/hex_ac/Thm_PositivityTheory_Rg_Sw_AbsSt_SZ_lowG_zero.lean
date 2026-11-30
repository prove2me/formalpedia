-- Prove2me | Theorems.hex_b8.hex_ac.Thm_PositivityTheory_Rg_Sw_AbsSt_SZ_lowG_zero
-- name    : PositivityTheory.Rg.Sw.AbsSt.SZ.lowG_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:44:37.923517+00:00
-- url     : https://prove2.me/theorems/b8ac3964-a4e3-4b40-bf93-91fc5f2e1890
-- title:
--   SZ: low G zero
-- statement:
--   The SZ construction uses the low G zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecZeroB.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecZeroB.lean#L38-L41

import Mathlib
import Definitions.hex_24.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecZeroA
import Definitions.hex_50.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecZeroB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set Polynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.SZ
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.SZ.lowG_zero : lowG n 0 = 1 := by sorry
