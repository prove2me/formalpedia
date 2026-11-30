-- Prove2me | Theorems.hex_88.hex_3a.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_local_spherical_function_ne_zero
-- name    : PositivityTheory.Rg.Sw.AbsSt.LocOpA.local_spherical_function_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:26:47.628137+00:00
-- url     : https://prove2.me/theorems/883ae5fe-bd6a-455e-a209-2d41e8fb1afa
-- title:
--   Loc Op A: local spherical function ne zero
-- statement:
--   The Loc Op A construction uses the local spherical function ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpB.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpB.lean#L34-L36

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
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
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.LocOpA.local_spherical_function_ne_zero (p q : ℤ) (g : GR n) : f0 p q (mR g) ≠ 0 := by sorry
