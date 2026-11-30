-- Prove2me | Theorems.hex_68.hex_72.Thm_GroundTheory_Automorphic_FourierWhittaker_mul_colBlock
-- name    : GroundTheory.Automorphic.FourierWhittaker.mul_colBlock
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:57.366771+00:00
-- url     : https://prove2.me/theorems/68725f40-c55e-5bb6-87a6-39abb3704770
-- title:
--   Fourier Whittaker: mul col Block
-- statement:
--   The Fourier Whittaker construction uses the mul col Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L247-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L247-L251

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

theorem GroundTheory.Automorphic.FourierWhittaker.mul_colBlock {m : ℕ} (h : Matrix (Fin j) (Fin j) R) (x : Fin j → R) :
    h * colBlock (m := m) x = colBlock (h.mulVec x) := by sorry
