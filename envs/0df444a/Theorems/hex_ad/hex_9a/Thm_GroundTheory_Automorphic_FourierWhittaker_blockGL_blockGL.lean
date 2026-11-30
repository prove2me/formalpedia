-- Prove2me | Theorems.hex_ad.hex_9a.Thm_GroundTheory_Automorphic_FourierWhittaker_blockGL_blockGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.blockGL_blockGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:57.028249+00:00
-- url     : https://prove2.me/theorems/ad9aeca7-6e70-5484-b7b9-579e3773b3c9
-- title:
--   Fourier Whittaker: block GL block GL
-- statement:
--   The Fourier Whittaker construction uses the block GL block GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L263-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L263-L267

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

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

theorem GroundTheory.Automorphic.FourierWhittaker.blockGL_blockGL {k : ℕ} (hk : k ≤ j) (hj : j ≤ n) (γ : GL (Fin k) R) :
    blockGL hj (blockGL hk γ) = blockGL (hk.trans hj) γ := by sorry
