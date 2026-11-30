-- Prove2me | Theorems.hex_99.hex_93.Thm_PositivityTheory_Rg_Sw_AbsSt_farRight
-- name    : PositivityTheory.Rg.Sw.AbsSt.farRight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:15:40.572377+00:00
-- url     : https://prove2.me/theorems/99932d15-66fa-5097-9098-de7089754a1e
-- title:
--   Abs St: far Right
-- statement:
--   The Abs St construction uses the far Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/FarRight.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/FarRight.lean#L110-L115

import Mathlib
import Definitions.hex_14.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SplitMul
import Definitions.hex_cd.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw

theorem PositivityTheory.Rg.Sw.AbsSt.farRight : Iwa → CayleyBlocksInvertible → Mult → HolParam → FarRight := by sorry
