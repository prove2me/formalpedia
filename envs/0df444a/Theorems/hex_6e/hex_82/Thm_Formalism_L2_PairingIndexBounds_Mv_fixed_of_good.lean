-- Prove2me | Theorems.hex_6e.hex_82.Thm_Formalism_L2_PairingIndexBounds_Mv_fixed_of_good
-- name    : Formalism.L2.PairingIndexBounds.Mv.fixed_of_good
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:30:16.107151+00:00
-- url     : https://prove2.me/theorems/6e824fc2-7c29-52f6-81cb-c776f3d4097a
-- title:
--   Mv: fixed of good
-- statement:
--   The Mv construction uses the fixed of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/GenModelXiOf.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/GenModelXiOf.lean#L10-L23

import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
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

theorem Formalism.L2.PairingIndexBounds.Mv.fixed_of_good {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (A B Λ₀ : AddSubgroup V)
    (g0 : GoodLat H α A B Λ₀) (θ : V → ℂ) (hθ : θ ∈ fixedBy H α Λ₀) :
    (∀ a ∈ Λ₀.addSubgroupOf A, wA H α A a θ = θ) ∧
      ∀ b, (∀ a ∈ Λ₀.addSubgroupOf A, cU H A B b a = 1) → wB H α B b θ = θ := by sorry
