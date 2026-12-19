-- Prove2me | Theorems.hex_c5.hex_d9.Thm_GlobalTheory_FieldPair_SpecTower_klt_of_tower
-- name    : GlobalTheory.FieldPair.SpecTower.klt_of_tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:20.5744+00:00
-- url     : https://prove2.me/theorems/c5d92110-2625-573c-bce3-bb25867a99ab
-- title:
--   Spec Tower: klt of tower
-- statement:
--   The Spec Tower construction uses the klt of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFractionRingOfIsLocModel.lean#L167-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFractionRingOfIsLocModel.lean#L167-L281

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryEffectiveUpEtaleTowerNormalLocalStatement
import Definitions.hex_b9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedOfIsEtaleTowerOverNormalLocalStatement
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientLastCoordinateEtaleTowerNormalLocaStatement
import Definitions.hex_36.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleTowerTrBasisAppendCoordinatesStatement
import Definitions.hex_36.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceDiscKaehlerWedgePermNegStatement
import Definitions.hex_30.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfKltRestrictStatement
import Definitions.hex_d8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairDataStatement
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingOfIsLocModel
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.SpecTower

theorem GlobalTheory.FieldPair.SpecTower.klt_of_tower (hP : GlobalTheory.Published.Principalisation) (r : ℕ) :
    ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (n : ℕ) (R : Subring K)
      (T : Subring L) (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T) (x : Fin n → R) (φ : R →₀ ℚ)
      (θ : T →₀ ℚ),
    IsEtTower cK R cL T ι ψ τ → TrBasis cK (fun i => (x i : K)) → (∀ g ∈ φ.support, g ≠ 0) →
    (∀ g ∈ θ.support, ψ g ≠ 0 ∧ 0 ≤ θ g) →
    EffAt cK n R (dForm cK (fun i => (x i : K))) (Finsupp.mapDomain (fun g : R => (g : K)) φ) →
    Klt cK n R (dForm cK (fun i => (x i : K)))
      (Finsupp.mapDomain (fun g : R => (g : K)) φ + Finsupp.mapDomain (fun g : T => ((ψ g : R) : K)) θ) →
    Klt cL (r + n) T (dForm cL (Fin.append (fun i => (τ i : L)) (fun i => (ι (x i) : L))))
      (Finsupp.mapDomain (fun g : R => (ι g : L)) φ + Finsupp.mapDomain (fun g : T => (g : L)) θ) := by sorry
