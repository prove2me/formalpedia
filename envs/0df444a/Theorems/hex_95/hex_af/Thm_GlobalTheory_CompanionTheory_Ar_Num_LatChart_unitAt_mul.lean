-- Prove2me | Theorems.hex_95.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_unitAt_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatChart.unitAt_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:17:48.031658+00:00
-- url     : https://prove2.me/theorems/95af410c-078d-527b-8f31-934d44fde8b7
-- title:
--   Lat Chart: unit At mul
-- statement:
--   The Lat Chart construction uses the unit At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeOne.lean#L435-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeOne.lean#L435-L438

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
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O]
  [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.LatChart.unitAt_mul {q : Cpt ξ} {a b : Ω} (ha : unitAt ξ q a) (hb : unitAt ξ q b) : unitAt ξ q (a * b) := by sorry
