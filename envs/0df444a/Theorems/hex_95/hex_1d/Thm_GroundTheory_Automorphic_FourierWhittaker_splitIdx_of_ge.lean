-- Prove2me | Theorems.hex_95.hex_1d.Thm_GroundTheory_Automorphic_FourierWhittaker_splitIdx_of_ge
-- name    : GroundTheory.Automorphic.FourierWhittaker.splitIdx_of_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:09:45.4197+00:00
-- url     : https://prove2.me/theorems/951dcf5a-03c3-4142-bb4f-33e750b0e3ba
-- title:
--   Fourier Whittaker: split Idx of ge
-- statement:
--   The Fourier Whittaker construction uses the split Idx of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L156-L160

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
variable {j : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.splitIdx_of_ge (hj : j ≤ n) (a : Fin n) (ha : j ≤ a.val) :
    splitIdx hj a = Sum.inr ⟨a.val - j, by omega⟩ := by sorry
