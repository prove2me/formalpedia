-- Prove2me | Theorems.hex_b3.hex_19.Thm_PositivityTheory_Rg_Sw_AbsSt_isCompact_inK
-- name    : PositivityTheory.Rg.Sw.AbsSt.isCompact_inK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:17:26.328131+00:00
-- url     : https://prove2.me/theorems/b319fc0a-fd38-516b-814b-959248838bfc
-- title:
--   Abs St: is Compact in K
-- statement:
--   The Abs St construction uses the is Compact in K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/IsEmbeddingEmbK.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/IsEmbeddingEmbK.lean#L17-L29

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_b1.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IsEmbeddingEmbK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.isCompact_inK : IsCompact {M : M2 n | InK M} := by sorry
