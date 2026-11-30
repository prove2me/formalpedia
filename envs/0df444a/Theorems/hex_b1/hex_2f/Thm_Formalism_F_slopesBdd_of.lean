-- Prove2me | Theorems.hex_b1.hex_2f.Thm_Formalism_F_slopesBdd_of
-- name    : Formalism.F.slopesBdd_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T16:55:20.268318+00:00
-- url     : https://prove2.me/theorems/b12ffd4c-5757-4c08-9337-55397e46f76e
-- title:
--   F: slopes Bdd of
-- statement:
--   The F construction uses the slopes Bdd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/SlopesBdd.lean#L56-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/SlopesBdd.lean#L56-L136

import Definitions.hex_4d.hex_11.Def_Formalism_LatticeSlopes_Statement
import Definitions.hex_71.hex_26.Def_Formalism_LatticeSlopes_CovolAntiSameRank
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_9d.hex_49.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolEqGram
import Definitions.hex_f6.hex_ca.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopesBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.F
universe u

theorem Formalism.F.slopesBdd_of (hG : GramDetLe.{u, 0, 0}) : SlopesBdd.{u} := by sorry
