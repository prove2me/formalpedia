-- Prove2me | Theorems.hex_95.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Fam_mem_coordLat_unitLat
-- name    : GlobalTheory.CompanionTheory.Ar.Fam.mem_coordLat_unitLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:17:13.263102+00:00
-- url     : https://prove2.me/theorems/95b728e5-3e80-5f1e-9529-4d96e24b09a4
-- title:
--   Fam: mem coord Lat unit Lat
-- statement:
--   The Fam construction uses the mem coord Lat unit Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsPreFamilyOfLatticeFamilyTwo.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsPreFamilyOfLatticeFamilyTwo.lean#L124-L131

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.Num
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg)
noncomputable section
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V] [Module Ω V]
open GlobalTheory.CompanionTheory.Ar.Fam
omit [IsDomain O] [IsDiscreteValuationRing O] [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Fam.mem_coordLat_unitLat (y : (Σ k, J k) → Ω) (h : CoordTie O ξ (mseg y)) (c : ∀ k, J k) (hc : mseg y c ≠ 0)
    (t : Ω) (a : Fin 1 → Ω) :
    a ∈ coordLat O y (unitLat ξ) (fun _ : Fin 1 => t) c ↔ a 0 * t ∈ chartRing O (mseg y) c := by sorry
