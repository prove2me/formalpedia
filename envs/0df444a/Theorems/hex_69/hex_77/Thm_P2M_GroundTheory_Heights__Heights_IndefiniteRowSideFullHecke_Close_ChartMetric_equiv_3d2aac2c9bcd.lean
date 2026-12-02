-- Prove2me | Theorems.hex_69.hex_77.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartMetric_equiv_3d2aac2c9bcd
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartMetric_equiv_3d2aac2c9bcd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:42.098159+00:00
-- url     : https://prove2.me/theorems/6977ebfb-f772-5aaf-bd7d-c0d9ba439046
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Metric equiv 3d2aac2c9bcd: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Metric equiv 3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Metric equiv 3d2aac2c9bcd construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Metric equiv 3d2aac2c9bcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/EvalConeConj.lean#L46-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/EvalConeConj.lean#L46-L83

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_ad.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeConj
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
open MvPolynomial _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartMetric_equiv_3d2aac2c9bcd :
    GroundTheory.Heights₂.Heights.ChartMetric.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartMetric.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«ChartMetric».«equiv» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartMetric_equiv_3d2aac2c9bcd
