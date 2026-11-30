-- Prove2me | Theorems.hex_7f.hex_0d.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_neg
-- name    : GroundTheory.Automorphic.FourierWhittaker.colGL_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:57.255933+00:00
-- url     : https://prove2.me/theorems/7f0df865-8415-5ae8-845e-4c000daaba31
-- title:
--   Fourier Whittaker: col GL neg
-- statement:
--   The Fourier Whittaker construction uses the col GL neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L132-L133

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

theorem GroundTheory.Automorphic.FourierWhittaker.colGL_neg (k : ℕ) (x : Fin k → R) : colGL (n := n) k (-x) = (colGL k x)⁻¹ := by sorry
