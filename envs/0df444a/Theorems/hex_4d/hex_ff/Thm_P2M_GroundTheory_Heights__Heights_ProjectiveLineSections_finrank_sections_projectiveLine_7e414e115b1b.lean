-- Prove2me | Theorems.hex_4d.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_finrank_sections_projectiveLine_7e414e115b1b
-- name    : P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_finrank_sections_projectiveLine_7e414e115b1b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:59.919266+00:00
-- url     : https://prove2.me/theorems/4dffc50b-7987-511b-90b8-8bcdecfc5be7
-- title:
--   P2 M Ground Theory Heights  Heights Projective Line Sections finrank sections projective Line 7e414e115b1b: P2 M Ground Theory Heights  Heights Projective Line Sections finrank sections projective Lin
-- statement:
--   The P2 M Ground Theory Heights  Heights Projective Line Sections finrank sections projective Line 7e414e115b1b construction uses the P2 M Ground Theory Heights  Heights Projective Line Sections finrank sections projective Line 7e414e115b1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L50-L52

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

theorem P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_finrank_sections_projectiveLine_7e414e115b1b (hb : MonomialBasis.Statement.{0}) (n : ℕ) :
    Module.finrank (𝓞 ℚ) ((self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 n)) = n + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjectiveLineSections».«finrank_sections_projectiveLine» := P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_finrank_sections_projectiveLine_7e414e115b1b
