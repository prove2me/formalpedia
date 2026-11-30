-- Prove2me | Theorems.hex_74.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_lattice_integral_439cf3b88f97
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_lattice_integral_439cf3b88f97
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:12.841398+00:00
-- url     : https://prove2.me/theorems/746932e0-4a61-5259-acc3-cfa68e7f4f4e
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points exists nat lattice integral 439cf3b88f97: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke C
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points exists nat lattice integral 439cf3b88f97 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close One Block Points exists nat lattice integral 439cf3b88f97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean#L37-L51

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_lattice_integral_439cf3b88f97 {m : ℕ} (L : Submodule (𝓞 K) (Fin m → K)) (hL : L.FG) :
    ∃ D : ℕ, 0 < D ∧ ∀ v ∈ L, ∀ j, IsIntegral ℤ ((D : K) * v j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«OneBlockPoints».«exists_nat_lattice_integral» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_lattice_integral_439cf3b88f97
