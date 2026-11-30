-- Prove2me | Theorems.hex_bd.hex_fe.Thm_PositivityTheory_Groth_AltC_run_sublist
-- name    : PositivityTheory.Groth.AltC.run_sublist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:33:21.998476+00:00
-- url     : https://prove2.me/theorems/bdfe5adb-3e71-5e8f-b6b7-280329d4e8f4
-- title:
--   Alt C: run sublist
-- statement:
--   The Alt C construction uses the run sublist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L118-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L118-L177

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_8d.hex_41.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_AltComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.AltC

theorem PositivityTheory.Groth.AltC.run_sublist {L b l : ℕ} {T : Finset ℕ} (hbl : b + l ≤ L) :
    ((List.range' b l).reverse).Sublist (wN L T) ↔ ∀ x, b < x → x < b + l → x ∈ T := by sorry
