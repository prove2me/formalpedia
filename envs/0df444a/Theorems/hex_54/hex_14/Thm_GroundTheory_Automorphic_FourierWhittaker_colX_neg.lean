-- Prove2me | Theorems.hex_54.hex_14.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_neg
-- name    : GroundTheory.Automorphic.FourierWhittaker.colX_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:57.037466+00:00
-- url     : https://prove2.me/theorems/54145f8a-b4a3-5354-b22c-af6ec1dccf0c
-- title:
--   Fourier Whittaker: col X neg
-- statement:
--   The Fourier Whittaker construction uses the col X neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L81-L82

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

theorem GroundTheory.Automorphic.FourierWhittaker.colX_neg (k : ℕ) (x : Fin k → R) : colX (n := n) k (-x) = -colX k x := by sorry
