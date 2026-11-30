-- Prove2me | Theorems.hex_83.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Mv_MovesU_of
-- name    : Formalism.L2.PairingIndexBounds.Mv.MovesU_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:52.841699+00:00
-- url     : https://prove2.me/theorems/830fe2f9-a7e6-5cdc-88ee-b34170178802
-- title:
--   Mv: Moves U of
-- statement:
--   The Mv construction uses the Moves U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L100-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L100-L234

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Mv.MovesU_of (hMv : Moves) (hID : IndexDual) : MovesU := by sorry
