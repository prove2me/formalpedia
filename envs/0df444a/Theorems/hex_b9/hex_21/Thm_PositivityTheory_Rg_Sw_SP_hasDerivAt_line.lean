-- Prove2me | Theorems.hex_b9.hex_21.Thm_PositivityTheory_Rg_Sw_SP_hasDerivAt_line
-- name    : PositivityTheory.Rg.Sw.SP.hasDerivAt_line
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:28:49.04166+00:00
-- url     : https://prove2.me/theorems/b921f35e-f373-4dd0-ba9a-e286fc0c5d7d
-- title:
--   SP: has Deriv At line
-- statement:
--   The SP construction uses the has Deriv At line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/BridgeH.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/BridgeH.lean#L14-L15

import Mathlib
import Definitions.hex_72.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeSt
import Definitions.hex_de.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.SP.hasDerivAt_line (x v : MC n) : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by sorry
