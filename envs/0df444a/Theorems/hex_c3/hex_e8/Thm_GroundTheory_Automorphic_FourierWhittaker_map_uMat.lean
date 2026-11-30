-- Prove2me | Theorems.hex_c3.hex_e8.Thm_GroundTheory_Automorphic_FourierWhittaker_map_uMat
-- name    : GroundTheory.Automorphic.FourierWhittaker.map_uMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:57.355838+00:00
-- url     : https://prove2.me/theorems/c3e84912-2b09-5261-8c38-427655d5c0be
-- title:
--   Fourier Whittaker: map u Mat
-- statement:
--   The Fourier Whittaker construction uses the map u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L61-L65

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

theorem GroundTheory.Automorphic.FourierWhittaker.map_uMat {S : Type*} [CommRing S] (f : R →+* S) (X : Pos n → R) :
    (uMat X).map f = uMat (fun p => f (X p)) := by sorry
