-- Prove2me | Theorems.hex_bb.hex_35.Thm_GroundTheory_Automorphic_FourierWhittaker_uN_colX_mul_uN_colX
-- name    : GroundTheory.Automorphic.FourierWhittaker.uN_colX_mul_uN_colX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:56.383467+00:00
-- url     : https://prove2.me/theorems/bb35f116-bb0c-53a5-9c84-cf01cb09c2d8
-- title:
--   Fourier Whittaker: u N col X mul u N col X
-- statement:
--   The Fourier Whittaker construction uses the u N col X mul u N col X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L115-L121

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

theorem GroundTheory.Automorphic.FourierWhittaker.uN_colX_mul_uN_colX (k : ℕ) (x y : Fin k → R) :
    uN (colX (n := n) k x) * uN (colX k y) = 0 := by sorry
