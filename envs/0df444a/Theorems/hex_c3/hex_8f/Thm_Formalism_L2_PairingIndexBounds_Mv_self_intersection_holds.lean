-- Prove2me | Theorems.hex_c3.hex_8f.Thm_Formalism_L2_PairingIndexBounds_Mv_self_intersection_holds
-- name    : Formalism.L2.PairingIndexBounds.Mv.self_intersection_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:57.017289+00:00
-- url     : https://prove2.me/theorems/c38f404a-0f5d-5df9-a7d3-30bb19a59874
-- title:
--   Mv: self intersection holds
-- statement:
--   The Mv construction uses the self intersection holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L58-L69

import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H

theorem Formalism.L2.PairingIndexBounds.Mv.self_intersection_holds : InterSelf := by sorry
