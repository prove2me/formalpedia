-- Prove2me | Theorems.hex_70.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_point_of_prime
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_point_of_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:22:36.609712+00:00
-- url     : https://prove2.me/theorems/70498e28-c6a1-5243-983e-83d3c60aed0f
-- title:
--   Lat Chart: exists point of prime
-- statement:
--   The Lat Chart construction uses the exists point of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeOne.lean#L375-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeOne.lean#L375-L422

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}

theorem GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_point_of_prime {W : Set (Cpt ξ)} (Z : Subalgebra ℤ Ω) (R : Subring Ω) (S : Set Ω)
    (hZR : ∀ z ∈ Z, z ∈ R) (hZreg : ∀ q ∈ W, ∀ z ∈ Z, z ∈ regAt ξ q)
    (hSZ : ∀ s ∈ S, s ∈ Z) (hSinv : ∀ s ∈ S, ∃ u ∈ R, u * s = 1)
    (hloc : ∀ t ∈ R, ∃ s ∈ S, s * t ∈ Z)
    (hpt : ∀ I : Ideal Z, I.IsPrime → ∃ q ∈ W, ∀ s : Z, s ∉ I ↔ unitAt ξ q (s : Ω))
    (P : Ideal R) (hP : P.IsPrime) :
    ∃ q ∈ W, (∀ s ∈ S, unitAt ξ q s) ∧ ∀ t : R, t ∉ P ↔ unitAt ξ q (t : Ω) := by sorry
