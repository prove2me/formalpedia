-- Prove2me | Theorems.hex_99.hex_d3.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_continuousOn_mlE
-- name    : PositivityTheory.Rg.Sw.Glob.DenseP.continuousOn_mlE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:56:57.743204+00:00
-- url     : https://prove2.me/theorems/99d3e91f-f99e-5137-9f25-1d15b8760f2b
-- title:
--   Dense P: continuous On ml E
-- statement:
--   The Dense P construction uses the continuous On ml E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseB.lean#L92-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseB.lean#L92-L109

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_6d.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DenseP.continuousOn_mlE : ContinuousOn (mlE (n := n)) {A | IsUnit A.det} := by sorry
