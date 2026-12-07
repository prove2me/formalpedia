-- Prove2me | Theorems.hex_8a.hex_50.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_eq_of_le_of_relIndex_1b7a13f3bf1f
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_eq_of_le_of_relIndex_1b7a13f3bf1f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:54.681523+00:00
-- url     : https://prove2.me/theorems/8a50a32f-22ed-5503-8cd3-c10c09fc8af7
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio eq of le of rel Index 1b7a13f3bf1f: P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio eq of le of rel Index 1b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio eq of le of rel Index 1b7a13f3bf1f construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Superlattice Ratio eq of le of rel Index 1b7a13f3bf1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PSuperlatticeRatio.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PSuperlatticeRatio.lean#L15-L25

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_eq_of_le_of_relIndex_1b7a13f3bf1f {A B C : Submodule ℤ ℂ} {p : ℕ} (hp : p.Prime) (hAB : A ≤ B)
    (hBC : B ≤ C) (hidx : A.toAddSubgroup.relIndex C.toAddSubgroup = p) (hne : ¬ B ≤ A) :
    B = C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«SuperlatticeRatio».«eq_of_le_of_relIndex» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_eq_of_le_of_relIndex_1b7a13f3bf1f
