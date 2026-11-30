-- Prove2me | Theorems.hex_54.hex_01.Thm_Formalism_L2_PairingIndexBounds_Mv_bichar_swap
-- name    : Formalism.L2.PairingIndexBounds.Mv.bichar_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:55:54.828964+00:00
-- url     : https://prove2.me/theorems/54011fdc-f95c-4a7e-9858-d1851a007ffc
-- title:
--   Mv: bichar swap
-- statement:
--   The Mv construction uses the bichar swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L87-L89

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

theorem Formalism.L2.PairingIndexBounds.Mv.bichar_swap {k : Type*} [Field k] {A B : Type*} [AddCommGroup A] [AddCommGroup B] {c : B → A → k}
    (h : IsBichar c) : IsBichar (fun a b => c b a) := by sorry
