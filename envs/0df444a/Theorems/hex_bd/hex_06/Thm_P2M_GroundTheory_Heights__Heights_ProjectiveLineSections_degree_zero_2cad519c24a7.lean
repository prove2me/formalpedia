-- Prove2me | Theorems.hex_bd.hex_06.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_degree_zero_2cad519c24a7
-- name    : P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_degree_zero_2cad519c24a7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:59.990192+00:00
-- url     : https://prove2.me/theorems/bd0611b6-7e84-5701-93c9-58f7a50e4a90
-- title:
--   P2 M Ground Theory Heights  Heights Projective Line Sections degree zero 2cad519c24a7: P2 M Ground Theory Heights  Heights Projective Line Sections degree zero 2cad519c24a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Projective Line Sections degree zero 2cad519c24a7 construction uses the P2 M Ground Theory Heights  Heights Projective Line Sections degree zero 2cad519c24a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L142-L145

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
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)

theorem P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_degree_zero_2cad519c24a7 (hb : MonomialBasis.Statement.{0}) (hm : L2MonomialOrthogonality.Statement) :
    (bundle hfin hl2 hflat hred hf hc hs hci 0).arithDegree = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjectiveLineSections».«degree_zero» := P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_degree_zero_2cad519c24a7
