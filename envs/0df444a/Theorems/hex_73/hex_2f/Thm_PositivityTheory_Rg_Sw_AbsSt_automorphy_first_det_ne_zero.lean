-- Prove2me | Theorems.hex_73.hex_2f.Thm_PositivityTheory_Rg_Sw_AbsSt_automorphy_first_det_ne_zero
-- name    : PositivityTheory.Rg.Sw.AbsSt.automorphy_first_det_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:42.082427+00:00
-- url     : https://prove2.me/theorems/732f1575-2ebe-59df-86d1-ff18c4a1a568
-- title:
--   Abs St: automorphy first det ne zero
-- statement:
--   The Abs St construction uses the automorphy first det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SphericalSectionContinuousNeZero.lean#L128-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SphericalSectionContinuousNeZero.lean#L128-L128

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_5c.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalSectionContinuousNeZero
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
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.automorphy_first_det_ne_zero (h : GR n) : (u1 (mR h)).det ≠ 0 := by sorry
