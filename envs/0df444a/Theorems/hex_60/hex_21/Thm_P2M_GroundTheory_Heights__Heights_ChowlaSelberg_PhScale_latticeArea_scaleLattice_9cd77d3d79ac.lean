-- Prove2me | Theorems.hex_60.hex_21.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeArea_scaleLattice_9cd77d3d79ac
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeArea_scaleLattice_9cd77d3d79ac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:03.771051+00:00
-- url     : https://prove2.me/theorems/60218877-f322-5bec-82d8-e3331289f596
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Area scale Lattice 9cd77d3d79ac: P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Area scale Lattice 9cd77d3d79ac
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Area scale Lattice 9cd77d3d79ac construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Area scale Lattice 9cd77d3d79ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L50-L60

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.PhScale

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeArea_scaleLattice_9cd77d3d79ac (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    latticeArea (scaleLattice c L.lattice) = ‖c‖ ^ 2 * latticeArea L.lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PhScale».«latticeArea_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeArea_scaleLattice_9cd77d3d79ac
