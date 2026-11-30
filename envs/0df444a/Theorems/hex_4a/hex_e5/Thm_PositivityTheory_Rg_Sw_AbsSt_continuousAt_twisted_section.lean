-- Prove2me | Theorems.hex_4a.hex_e5.Thm_PositivityTheory_Rg_Sw_AbsSt_continuousAt_twisted_section
-- name    : PositivityTheory.Rg.Sw.AbsSt.continuousAt_twisted_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:59:34.65987+00:00
-- url     : https://prove2.me/theorems/4ae51b59-15de-5676-a80d-98511c78e106
-- title:
--   Abs St: continuous At twisted section
-- statement:
--   The Abs St construction uses the continuous At twisted section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L33-L39

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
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

theorem PositivityTheory.Rg.Sw.AbsSt.continuousAt_twisted_section {n : ℕ} (p q : ℕ) (e : ℤ) (M : M2 n) (h0 : M.det ≠ 0) (h1 : (u1 M).det ≠ 0)
    (h2 : (u2 M).det ≠ 0) : ContinuousAt (twistedScalarSection p q e) M := by sorry
