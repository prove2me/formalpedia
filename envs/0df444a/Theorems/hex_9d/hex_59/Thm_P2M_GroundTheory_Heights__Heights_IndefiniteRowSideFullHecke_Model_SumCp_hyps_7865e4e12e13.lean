-- Prove2me | Theorems.hex_9d.hex_59.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SumCp_hyps_7865e4e12e13
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SumCp_hyps_7865e4e12e13
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T13:25:12.416345+00:00
-- url     : https://prove2.me/theorems/9d59a7b2-8133-5793-bae1-2a35dfdf4510
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Sum Cp hyps 7865e4e12e13: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Sum Cp hyps 7865e4e12e13
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Sum Cp hyps 7865e4e12e13 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Sum Cp hyps 7865e4e12e13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/IsIsoPullbackObjUnitToUnit.lean#L503-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/IsIsoPullbackObjUnitToUnit.lean#L503-L509

import Mathlib
import Definitions.hex_9d.hex_1e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleSheaf
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace MonoidalCategory
open GroundTheory.Arith.SchemeCoh
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SumCp_hyps_7865e4e12e13 : (1 : ℤ) ≠ 0 ∧ (2 : ℝ) ≤ 3 ∧ ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime ∧ (p : ℝ) ≤ 3 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«SumCp».«hyps» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SumCp_hyps_7865e4e12e13
