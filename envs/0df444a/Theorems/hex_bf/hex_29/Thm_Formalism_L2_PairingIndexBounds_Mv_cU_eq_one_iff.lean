-- Prove2me | Theorems.hex_bf.hex_29.Thm_Formalism_L2_PairingIndexBounds_Mv_cU_eq_one_iff
-- name    : Formalism.L2.PairingIndexBounds.Mv.cU_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:47.549146+00:00
-- url     : https://prove2.me/theorems/bf2966f4-857a-564a-bbf7-98b275217ffe
-- title:
--   Mv: c U eq one iff
-- statement:
--   The Mv construction uses the c U eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L55-L71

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

theorem Formalism.L2.PairingIndexBounds.Mv.cU_eq_one_iff (H : Sesq V) (A B : AddSubgroup V) (b : B) (a : A) :
    cU H A B b a = 1 ↔ ∃ m : ℤ, altE H (a : V) (b : V) = m := by sorry
