-- Prove2me | Theorems.hex_77.hex_9d.Thm_PositivityTheory_Xgn_LatticeChartPoints_basic_nbhd
-- name    : PositivityTheory.Xgn.LatticeChartPoints.basic_nbhd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:23.912774+00:00
-- url     : https://prove2.me/theorems/779d5488-8835-582f-8273-303c7fa3a90e
-- title:
--   Lattice Chart Points: basic nbhd
-- statement:
--   The Lattice Chart Points construction uses the basic nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeChartPoints.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeChartPoints.lean#L97-L108

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembership
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeChartPoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type}
open GlobalTheory.CompanionTheory.Ar.ChartPrimes

theorem PositivityTheory.Xgn.LatticeChartPoints.basic_nbhd (x : κ → Ω) (T : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0) (q : Cpt ξ) (hq : InChart ξ x c q)
    (U : X.Opens) (hU : q.1 ∈ U) : ∃ g ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c), unitAt ξ q g ∧
      ∀ q' : Cpt ξ, InChart ξ x c q' → unitAt ξ q' g → q'.1 ∈ U := by sorry
