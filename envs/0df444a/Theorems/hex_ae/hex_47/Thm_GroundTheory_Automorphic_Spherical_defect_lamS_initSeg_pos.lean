-- Prove2me | Theorems.hex_ae.hex_47.Thm_GroundTheory_Automorphic_Spherical_defect_lamS_initSeg_pos
-- name    : GroundTheory.Automorphic.Spherical.defect_lamS_initSeg_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:25.629656+00:00
-- url     : https://prove2.me/theorems/ae47003d-8be0-5741-9ca3-9661a5b19261
-- title:
--   Spherical: defect lam S init Seg pos
-- statement:
--   The Spherical construction uses the defect lam S init Seg pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L208-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L208-L227

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.defect_lamS_initSeg_pos {r : ℕ} (hr : r < n) (hr0 : 0 < r) :
    0 < defect (lamS (initSeg hr.le)) := by sorry
