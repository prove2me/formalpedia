-- Prove2me | Theorems.hex_ca.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeDiscr_scaleLattice_f37e8793911e
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeDiscr_scaleLattice_f37e8793911e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:47.343389+00:00
-- url     : https://prove2.me/theorems/ca91b88e-8b11-5a3c-a255-f28861751c9a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Discr scale Lattice f37e8793911e: P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Discr scale Lattice f37e879391
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Discr scale Lattice f37e8793911e construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Ph Scale lattice Discr scale Lattice f37e8793911e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhScale.lean#L25-L28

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeDiscr_scaleLattice_f37e8793911e (Λ : Submodule ℤ ℂ) {c : ℂ} (hc : c ≠ 0) :
    latticeDiscr (scaleLattice c Λ) = (c ^ 12)⁻¹ * latticeDiscr Λ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PhScale».«latticeDiscr_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeDiscr_scaleLattice_f37e8793911e
