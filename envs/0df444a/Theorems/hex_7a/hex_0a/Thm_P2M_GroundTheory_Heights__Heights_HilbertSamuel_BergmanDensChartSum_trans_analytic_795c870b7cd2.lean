-- Prove2me | Theorems.hex_7a.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_analytic_795c870b7cd2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_analytic_795c870b7cd2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:18:19.788074+00:00
-- url     : https://prove2.me/theorems/7a0a0136-a1dc-495b-8e94-76b7aa717c6c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum trans analytic 795c870b7cd2: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum trans analytic 795c870b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum trans analytic 795c870b7cd2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum trans analytic 795c870b7cd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L32-L36

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_analytic_795c870b7cd2 (j k : Fin A.n) :
    AnalyticOnNhd ℂ ((A.chart j).symm.trans (A.chart k))
      ((A.chart j).symm.trans (A.chart k)).source := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«trans_analytic» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_analytic_795c870b7cd2
