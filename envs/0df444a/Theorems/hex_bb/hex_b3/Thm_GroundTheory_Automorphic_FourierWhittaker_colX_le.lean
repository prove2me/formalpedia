-- Prove2me | Theorems.hex_bb.hex_b3.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_le
-- name    : GroundTheory.Automorphic.FourierWhittaker.colX_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:58.287139+00:00
-- url     : https://prove2.me/theorems/bbb34fec-533c-5731-80f0-d5ac42a0d1ea
-- title:
--   Fourier Whittaker: col X le
-- statement:
--   The Fourier Whittaker construction uses the col X le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L107-L113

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

theorem GroundTheory.Automorphic.FourierWhittaker.colX_le (k : ℕ) (x : Fin k → R) (p : Pos n) (hp : p.1.2.val ≤ k - 1 ∨ k < p.1.2.val) :
    colX k x p = 0 := by sorry
