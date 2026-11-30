-- Prove2me | Theorems.hex_d8.hex_b8.Thm_PositivityTheory_Groth_AltC_nodup_wN
-- name    : PositivityTheory.Groth.AltC.nodup_wN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:27.763136+00:00
-- url     : https://prove2.me/theorems/d8b8847b-ece2-562a-994a-3dfbdeef9cdd
-- title:
--   Alt C: nodup w N
-- statement:
--   The Alt C construction uses the nodup w N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L105-L112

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

theorem PositivityTheory.Groth.AltC.nodup_wN (L : ℕ) (T : Finset ℕ) : (wN L T).Nodup := by sorry
