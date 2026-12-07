-- Prove2me | Theorems.hex_9e.hex_16.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_latticeDiscr_scale_latticeOfTau_1598ecffee43
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_latticeDiscr_scale_latticeOfTau_1598ecffee43
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:26.580763+00:00
-- url     : https://prove2.me/theorems/9e162761-7a31-57b9-b5db-901f669bf759
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio lattice Discr scale lattice Of Tau 1598ecffee43: P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio lattice Dis
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio lattice Discr scale lattice Of Tau 1598ecffee43 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio lattice Discr scale lattice Of Tau 1598ecffee43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PSuperlatticeRatio.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PSuperlatticeRatio.lean#L31-L34

import Mathlib
import Definitions.hex_4a.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_SuperlatticeRatio
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
import Definitions.hex_44.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PSuperlatticeRatio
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_latticeDiscr_scale_latticeOfTau_1598ecffee43 {c : ℂ} (hc : c ≠ 0) (σ : ℍ) :
    latticeDiscr (scaleLattice c (latticeOfTau σ).lattice) =
      (c ^ 12)⁻¹ * ((2 * Real.pi) ^ 12 * discriminant σ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«SuperlatticeRatio».«latticeDiscr_scale_latticeOfTau» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_latticeDiscr_scale_latticeOfTau_1598ecffee43
