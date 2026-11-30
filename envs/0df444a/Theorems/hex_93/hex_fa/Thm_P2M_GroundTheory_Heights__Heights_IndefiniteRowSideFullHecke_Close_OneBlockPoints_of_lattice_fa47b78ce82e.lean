-- Prove2me | Theorems.hex_93.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_of_lattice_fa47b78ce82e
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_of_lattice_fa47b78ce82e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:17.138635+00:00
-- url     : https://prove2.me/theorems/93faa675-789c-500f-94e9-168c1e761364
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points of lattice fa47b78ce82e: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Po
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points of lattice fa47b78ce82e construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points of lattice fa47b78ce82e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L223-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L223-L247

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]
open Classical

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_of_lattice_fa47b78ce82e (hA : Heights.OneBlockPoints.Statement) : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«OneBlockPoints».«of_lattice» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_of_lattice_fa47b78ce82e
