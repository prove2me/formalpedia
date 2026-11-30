-- Prove2me | Theorems.hex_87.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_bergmanDens_continuous_34da6b3244e4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_bergmanDens_continuous_34da6b3244e4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:40.827158+00:00
-- url     : https://prove2.me/theorems/87bccc74-6c16-5184-a42a-8a020270dfd0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable bergman Dens continuous 34da6b3244e4: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable bergman Dens
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable bergman Dens continuous 34da6b3244e4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable bergman Dens continuous 34da6b3244e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L258-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L258-L265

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
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_bergmanDens_continuous_34da6b3244e4 (W : Weight L) (dV : SmoothVolume A) :
    Continuous (bergmanDens W dV) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensIntegrable».«bergmanDens_continuous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_bergmanDens_continuous_34da6b3244e4
