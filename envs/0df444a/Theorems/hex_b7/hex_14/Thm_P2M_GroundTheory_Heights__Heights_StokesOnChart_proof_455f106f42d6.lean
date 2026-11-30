-- Prove2me | Theorems.hex_b7.hex_14.Thm_P2M_GroundTheory_Heights__Heights_StokesOnChart_proof_455f106f42d6
-- name    : P2M_GroundTheory_Heights__Heights_StokesOnChart_proof_455f106f42d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:11.97913+00:00
-- url     : https://prove2.me/theorems/b7141071-0d5c-5c58-a15e-017ad37b767e
-- title:
--   P2 M Ground Theory Heights  Heights Stokes On Chart proof 455f106f42d6: P2 M Ground Theory Heights  Heights Stokes On Chart proof 455f106f42d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Stokes On Chart proof 455f106f42d6 construction uses the P2 M Ground Theory Heights  Heights Stokes On Chart proof 455f106f42d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PStokesOnChart.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PStokesOnChart.lean#L12-L45

import Mathlib
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_38.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PStokesOffDiscriminant
import Definitions.hex_50.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCutOffLimit
import Definitions.hex_51.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PStokesOnChart
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_41.hex_35.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_proof_a542ea656de7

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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_StokesOnChart_proof_455f106f42d6 (hD : ComplexSets.DiscriminantCover.Statement) (hL : CutOffLimit.Statement) :
    StokesOnChart.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StokesOnChart».«proof» := P2M_GroundTheory_Heights__Heights_StokesOnChart_proof_455f106f42d6
