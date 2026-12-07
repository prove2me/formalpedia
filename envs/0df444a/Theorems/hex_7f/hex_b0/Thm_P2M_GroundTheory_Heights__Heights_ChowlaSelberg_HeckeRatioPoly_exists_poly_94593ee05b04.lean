-- Prove2me | Theorems.hex_7f.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_exists_poly_94593ee05b04
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_exists_poly_94593ee05b04
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:08.711754+00:00
-- url     : https://prove2.me/theorems/7fb05cb6-b5d2-52c0-9b95-162baeb65f59
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly exists poly 94593ee05b04: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly exists poly 94593ee05b04
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly exists poly 94593ee05b04 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly exists poly 94593ee05b04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoly.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoly.lean#L24-L29

import Mathlib
import Definitions.hex_81.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoly
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Definitions.hex_a2.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_65.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesRing
import Definitions.hex_06.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesInv
import Definitions.hex_f9.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PDeltaIntSeries
import Definitions.hex_22.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesNorm
import Definitions.hex_6f.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioHolo
import Definitions.hex_9c.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoly
import Theorems.hex_1c.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_poly_562d4604b210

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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoly

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_exists_poly_94593ee05b04 (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∃ Q : ℤ[X], ∀ τ : ℍ, (heckeRatios ⟨p, hp.pos⟩ τ).esymm k = aeval (modularJ τ) Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoly».«exists_poly» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_exists_poly_94593ee05b04
