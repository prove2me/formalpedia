-- Prove2me | Theorems.hex_a5.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_cons_succ_34bdb574b7ca
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_cons_succ_34bdb574b7ca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:58.199647+00:00
-- url     : https://prove2.me/theorems/a5a2b165-b41f-5a50-b124-64331b13693a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm cons succ 34bdb574b7ca: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm cons succ 34bdb574
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm cons succ 34bdb574b7ca construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Expansion esymm cons succ 34bdb574b7ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioExpansion.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PHeckeRatioExpansion.lean#L19-L22

import Mathlib
import Definitions.hex_2a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioExpansion
import Definitions.hex_2d.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_IntSeriesRing
import Definitions.hex_4d.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_IntSeriesInv
import Definitions.hex_f0.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_DeltaIntSeries
import Definitions.hex_53.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_IntSeriesNorm
import Definitions.hex_b5.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioHolo
import Definitions.hex_a2.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioExpansion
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
open UpperHalfPlane ModularForm PowerSeries Complex
open scoped Real Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_cons_succ_34bdb574b7ca {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioExpansion».«esymm_cons_succ» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioExpansion_esymm_cons_succ_34bdb574b7ca
