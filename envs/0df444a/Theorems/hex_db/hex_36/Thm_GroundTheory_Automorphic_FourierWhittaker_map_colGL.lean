-- Prove2me | Theorems.hex_db.hex_36.Thm_GroundTheory_Automorphic_FourierWhittaker_map_colGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.map_colGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:57.465756+00:00
-- url     : https://prove2.me/theorems/db36677d-bea5-5cb0-b22d-40ba2a86b38b
-- title:
--   Fourier Whittaker: map col GL
-- statement:
--   The Fourier Whittaker construction uses the map col GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L135-L142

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

theorem GroundTheory.Automorphic.FourierWhittaker.map_colGL {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x : Fin k → R) :
    ((colGL (n := n) k x : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map f =
      (colGL (n := n) k (fun i => f (x i)) : GL (Fin n) S) := by sorry
