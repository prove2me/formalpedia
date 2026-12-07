-- Prove2me | Theorems.hex_63.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_scale_of_ne_zero_1c84721747e8
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_scale_of_ne_zero_1c84721747e8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:31.086934+00:00
-- url     : https://prove2.me/theorems/637f256d-686d-5352-b897-603134db0008
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr scale of ne zero 1c84721747e8: P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr scale of ne zero 1c84721747e8
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr scale of ne zero 1c84721747e8 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg lattice Discr scale of ne zero 1c84721747e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrincipal.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrincipal.lean#L21-L24

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_scale_of_ne_zero_1c84721747e8 (Λ : Submodule ℤ ℂ) {c : ℂ} (hc : c ≠ 0) :
    latticeDiscr (scaleLattice c Λ) = (c ^ 12)⁻¹ * latticeDiscr Λ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«latticeDiscr_scale_of_ne_zero» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_scale_of_ne_zero_1c84721747e8
