-- Prove2me | Theorems.hex_cc.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_monoBasis_apply_931169a69a93
-- name    : P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_monoBasis_apply_931169a69a93
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:47.274315+00:00
-- url     : https://prove2.me/theorems/cc52a483-b6a1-54d0-a24d-5f79b3b995fc
-- title:
--   P2 M Ground Theory Heights  Heights Projective Line Sections mono Basis apply 931169a69a93: P2 M Ground Theory Heights  Heights Projective Line Sections mono Basis apply 931169a69a93
-- statement:
--   The P2 M Ground Theory Heights  Heights Projective Line Sections mono Basis apply 931169a69a93 construction uses the P2 M Ground Theory Heights  Heights Projective Line Sections mono Basis apply 931169a69a93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L45-L48

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections

theorem P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_monoBasis_apply_931169a69a93 (hb : MonomialBasis.Statement.{0}) (n : ℕ) (k : Fin (n + 1)) :
    monoBasis hb n k = monoSection n k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjectiveLineSections».«monoBasis_apply» := P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_monoBasis_apply_931169a69a93
