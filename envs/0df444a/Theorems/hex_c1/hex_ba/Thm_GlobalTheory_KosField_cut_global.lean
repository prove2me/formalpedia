-- Prove2me | Theorems.hex_c1.hex_ba.Thm_GlobalTheory_KosField_cut_global
-- name    : GlobalTheory.KosField.cut_global
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:58:40.855378+00:00
-- url     : https://prove2.me/theorems/c1ba8bc0-5443-5136-877a-815655366768
-- title:
--   Kos Field: cut global
-- statement:
--   The Kos Field construction uses the cut global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulSectionsExactAlgClosedPolarisedAV.lean#L317-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulSectionsExactAlgClosedPolarisedAV.lean#L317-L395

import Mathlib
import Definitions.hex_25.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemSpanOfForallGermMemSpan
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsMaximalOfFinitePrimes
import Definitions.hex_3a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulExactOfRegular
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CubeCutRegularSequence
import Definitions.hex_75.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RingKrullDimLocalizationQuotientLe
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.KosField
variable {X : Scheme.{0}} {L : LB X} {n l l' : ℤ} {V W : X.Opens}
variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {κ : Type} (D : κ → X.Opens)

theorem GlobalTheory.KosField.cut_global {K : Type} [Field K] (p : X ⟶ Sp K) [IsSeparated p] (hp : LocallyOfFiniteType p)
    [CompactSpace X] (hL : L.IsLB) {g : ℕ} (s : Fin g → LB.Sec (pw L n)) (hn : 0 < n)
    (hZ : Set.Finite {y : X | ∀ i, y ∉ Out.nonzeroLocus (s i)})
    (hreg : ∀ (V : X.Opens) (k : L.ι) (h : V ≤ L.U k), IsAffineOpen V →
      RingTheory.Sequence.IsWeaklyRegular Γ(X, V) (List.ofFn fun i => rs X h (sf (s i) k)))
    (hvan : ∀ (l : ℤ) (I : Type) [LinearOrder I] [Fintype I] (D : I → X.Opens), 1 ≤ l →
      (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → ∀ q, (cubeComplex (secCube p (pw L l) D)).ExactAt q)
    (c : X → L.ι) (hc : ∀ y, y ∈ L.U (c y)) :
    (∀ (i : Fin g) (l : ℤ) (y : LB.Sec (pw L l)) (ta : Fin g → LB.Sec (pw L l)), (i : ℕ) * n < l →
      (∀ k, sf (s i) k * sf y k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => (j : ℕ) < i), sf (s j) k * sf (ta j) k) →
      ∀ d : ℤ, d = l - n → ∃ tb : Fin g → LB.Sec (pw L d), ∀ k, sf y k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin g => (j : ℕ) < i), sf (s j) k * sf (tb j) k) ∧
    ∀ l : ℤ, g * n < l →
      (∀ a : ∀ y : X, X.presheaf.stalk y, ∃ sg : LB.Sec (pw L l), ∀ y, (∀ i, y ∉ Out.nonzeroLocus (s i)) →
        gs (𝟙 X) y (L.U (c y)) (sf sg (c y)) - a y ∈ zI s y (c y)) ∧
      ∀ sg : LB.Sec (pw L l), (∀ y, (∀ i, y ∉ Out.nonzeroLocus (s i)) →
        gs (𝟙 X) y (L.U (c y)) (sf sg (c y)) ∈ zI s y (c y)) →
        ∀ d : ℤ, d = l - n → ∃ ta : Fin g → LB.Sec (pw L d), ∀ k, sf sg k = ∑ j, sf (s j) k * sf (ta j) k := by sorry
