-- Prove2me | Theorems.hex_c7.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_valAt_quot
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.valAt_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:44.158925+00:00
-- url     : https://prove2.me/theorems/c7efff19-9233-5752-8198-4aec5d46a58d
-- title:
--   Intr: val At quot
-- statement:
--   The Intr construction uses the val At quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFormNotInCoordIdeal.lean#L200-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFormNotInCoordIdeal.lean#L200-L219

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.valAt_quot {ξ : Spec (CommRingCat.of Ω) ⟶ X} {U : X.Opens} (hη : genPt ξ ∈ U)
    (sp : ∀ q : X, q ∈ U → genPt ξ ⤳ q) (z : Spec (CommRingCat.of ℂ) ⟶ X)
    (hz : z (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U) (su sv : Γ(X, U))
    (hv : (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz sv) ≠ 0) :
    ValAt ξ z (ev ξ U hη su / ev ξ U hη sv)
      ((Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz su) /
        (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz sv)) := by sorry
