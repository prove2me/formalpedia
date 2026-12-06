-- Prove2me | Theorems.hex_aa.hex_73.Thm_GlobalTheory_CompHt_FormalChar_exists_tv_of_values
-- name    : GlobalTheory.CompHt.FormalChar.exists_tv_of_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:52:00.003564+00:00
-- url     : https://prove2.me/theorems/aa731b39-7f19-508d-8d94-88f3812e5842
-- title:
--   Formal Char: exists tv of values
-- statement:
--   The Formal Char construction uses the exists tv of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L257-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L257-L296

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.FormalChar
open GlobalTheory.KernelNoTorsion GlobalTheory.TorsionCharacter GlobalTheory.TangentPow GlobalTheory.GmPoints
variable {p : ℕ} {O : Type} [CommRing O] {G : Over (Sp O)}
  (Val : ∀ (R : Type) [CommRing R] [Algebra O R], (specO O R ⟶ G) → R → Prop)
variable {Val}
variable [GrpObj G]
  (hmap : ∀ (R R' : Type) [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R'] (θ : R →ₐ[O] R') g k,
    Val R g k → Val R' (ptMap θ ≫ g) (θ k))
  (huniq : ∀ (R : Type) [CommRing R] [Algebra O R] g k k', Val R g k → Val R g k' → k = k')
  (hone : ∀ (R : Type) [CommRing R] [Algebra O R], IsNilpotent (p : R) → Val R 1 1)
  (hmul : ∀ (R : Type) [CommRing R] [Algebra O R] g g' k k', Val R g k → Val R g' k' → Val R (g * g') (k * k'))
  (hex : ∀ (R : Type) [CommRing R] [Algebra O R], IsNilpotent (p : R) → ∀ I : Ideal R, IsNilpotent I →
    ∀ g, ptMap (Ideal.Quotient.mkₐ O I) ≫ g = 1 → ∃ k, Val R g k)
include hmap huniq hone hmul hex

theorem GlobalTheory.CompHt.FormalChar.exists_tv_of_values {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} [Algebra O C]
    (hv : v.Integers O) (hp : p ≠ 0) [hc : IsAdicComplete (Ideal.span {(p : O)}) O] [IsCommMonObj G]
    (hG : ∀ N, 1 ≤ N → IsFinite (torsion G N).hom ∧ Flat (torsion G N).hom) :
    ∃ χ : Tv G p, ∀ (n : ℕ) (R : Type) [CommRing R] [Algebra O R], (p : R) ^ n = 0 →
      ∀ w : specO O (DualNumber R) ⟶ torsion G (p ^ n),
        ptMap (TrivSqZeroExt.fstHom O R R) ≫ w ≫ torsion.ι G (p ^ n) = 1 →
        ∀ k, Val _ (w ≫ torsion.ι G (p ^ n)) k → (unitOf (w ≫ χ.χ n) : DualNumber R) = k := by sorry
