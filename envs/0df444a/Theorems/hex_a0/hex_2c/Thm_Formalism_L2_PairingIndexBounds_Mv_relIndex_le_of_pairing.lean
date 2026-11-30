-- Prove2me | Theorems.hex_a0.hex_2c.Thm_Formalism_L2_PairingIndexBounds_Mv_relIndex_le_of_pairing
-- name    : Formalism.L2.PairingIndexBounds.Mv.relIndex_le_of_pairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:55.95396+00:00
-- url     : https://prove2.me/theorems/a02c9fd5-2b86-526c-82c3-7bf092987d7c
-- title:
--   Mv: rel Index le of pairing
-- statement:
--   The Mv construction uses the rel Index le of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/RelIndexLeOfPairing.lean#L14-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/RelIndexLeOfPairing.lean#L14-L71

import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Definitions.hex_6a.hex_f6.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_FourierTransformIdentityHolds
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_RelIndexLeOfPairing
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
variable {k : Type*} [Field k] {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

theorem Formalism.L2.PairingIndexBounds.Mv.relIndex_le_of_pairing (d : G' → G → k) (hd : IsBichar d) (M N : AddSubgroup G) (M' N' : AddSubgroup G')
    (h1 : ∀ y ∈ N', ∀ x ∈ M, x ∈ N → d y x = 1) (h2 : ∀ y ∈ N', (∀ x ∈ N, d y x = 1) → y ∈ M')
    (hfin : M.relIndex N ≠ 0) : M'.relIndex N' ≠ 0 ∧ M'.relIndex N' ≤ M.relIndex N := by sorry
