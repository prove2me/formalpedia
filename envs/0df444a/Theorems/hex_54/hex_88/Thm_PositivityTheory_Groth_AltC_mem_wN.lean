-- Prove2me | Theorems.hex_54.hex_88.Thm_PositivityTheory_Groth_AltC_mem_wN
-- name    : PositivityTheory.Groth.AltC.mem_wN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:28.416145+00:00
-- url     : https://prove2.me/theorems/54887f28-3beb-5657-85aa-b358dd0cd9d2
-- title:
--   Alt C: mem w N
-- statement:
--   The Alt C construction uses the mem w N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L101-L103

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

theorem PositivityTheory.Groth.AltC.mem_wN {L x : ℕ} {T : Finset ℕ} : x ∈ wN L T ↔ x < L := by sorry
