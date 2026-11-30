-- Prove2me | Theorems.hex_b4.hex_04.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_eq_blockGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.colGL_eq_blockGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:56.312025+00:00
-- url     : https://prove2.me/theorems/b404ee87-e1cf-50df-85b4-53aeb8538b61
-- title:
--   Fourier Whittaker: col GL eq block GL
-- statement:
--   The Fourier Whittaker construction uses the col GL eq block GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L269-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L269-L273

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

theorem GroundTheory.Automorphic.FourierWhittaker.colGL_eq_blockGL {i : ℕ} (hi : i < j) (hj : j ≤ n) (ξ : Fin i → R) :
    colGL (n := n) i ξ = blockGL hj (colGL (n := j) i ξ) := by sorry
