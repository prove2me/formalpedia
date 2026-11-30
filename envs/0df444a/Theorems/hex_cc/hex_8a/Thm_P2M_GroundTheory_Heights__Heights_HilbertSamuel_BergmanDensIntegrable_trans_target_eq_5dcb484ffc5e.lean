-- Prove2me | Theorems.hex_cc.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_target_eq_5dcb484ffc5e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_target_eq_5dcb484ffc5e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:32.728855+00:00
-- url     : https://prove2.me/theorems/cc8a83e4-7a31-5531-8760-186d003f672b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable trans target eq 5dcb484ffc5e: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable trans target eq 5dcb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable trans target eq 5dcb484ffc5e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable trans target eq 5dcb484ffc5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L27-L30

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_target_eq_5dcb484ffc5e (j k : Fin A.n) :
    ((A.chart j).symm.trans (A.chart k)).target =
      (A.chart k).target ∩ (A.chart k).symm ⁻¹' (A.chart j).source := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensIntegrable».«trans_target_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_target_eq_5dcb484ffc5e
