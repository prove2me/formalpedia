-- Prove2me | Theorems.hex_4e.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_lattice_scalePair_81324df57895
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_lattice_scalePair_81324df57895
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:43.555786+00:00
-- url     : https://prove2.me/theorems/4ef2fe06-8a9f-5a9e-a39b-4341be363551
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice scale Pair 81324df57895: P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice scale Pair 81324df57895
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice scale Pair 81324df57895 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice scale Pair 81324df57895 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L42-L44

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_lattice_scalePair_81324df57895 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    (scalePair L hc).lattice = scaleLattice c L.lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PhScale».«lattice_scalePair» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_lattice_scalePair_81324df57895
