-- Prove2me | Theorems.hex_d7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaleLattice_latticeOfTau_66d9722f64a3
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaleLattice_latticeOfTau_66d9722f64a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:28.194898+00:00
-- url     : https://prove2.me/theorems/d7eb93e2-a3fb-5539-b573-970467bf70ca
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scale Lattice lattice Of Tau 66d9722f64a3: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scale Lattice lattice Of Tau 66d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scale Lattice lattice Of Tau 66d9722f64a3 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean scale Lattice lattice Of Tau 66d9722f64a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L31-L34

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaleLattice_latticeOfTau_66d9722f64a3 (c : ℂ) (τ : ℍ) :
    scaleLattice c (latticeOfTau τ).lattice = Submodule.span ℤ {c * τ, c} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«scaleLattice_latticeOfTau» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaleLattice_latticeOfTau_66d9722f64a3
