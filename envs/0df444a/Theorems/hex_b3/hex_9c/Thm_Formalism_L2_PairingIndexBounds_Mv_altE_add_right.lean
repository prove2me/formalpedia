-- Prove2me | Theorems.hex_b3.hex_9c.Thm_Formalism_L2_PairingIndexBounds_Mv_altE_add_right
-- name    : Formalism.L2.PairingIndexBounds.Mv.altE_add_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:55.649302+00:00
-- url     : https://prove2.me/theorems/b39c9c63-2101-57de-aac0-348e9b331492
-- title:
--   Mv: alt E add right
-- statement:
--   The Mv construction uses the alt E add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/HeisenbergUnitaryHolds.lean#L17-L18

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Mv.altE_add_right (H : Sesq V) (a b b' : V) : altE H a (b + b') = altE H a b + altE H a b' := by sorry
