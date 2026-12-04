-- Prove2me | Theorems.hex_d2.hex_32.Thm_GlobalTheory_CoordSep_value_eq_of_span
-- name    : GlobalTheory.CoordSep.value_eq_of_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:45:49.298258+00:00
-- url     : https://prove2.me/theorems/d232f511-1617-5451-a0d3-2b0068532d57
-- title:
--   Coord Sep: value eq of span
-- statement:
--   The Coord Sep construction uses the value eq of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaCoordinatesExistUniqueSeparatePoints.lean#L113-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaCoordinatesExistUniqueSeparatePoints.lean#L113-L135

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.CoordSep
open GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {k : ℤ}

theorem GlobalTheory.CoordSep.value_eq_of_span (hL : L.IsLB) {I : Type} {t : I → LB.Sec (LPow A L k T)} {z z' : T ⟶ A} {τ : Frame L k z}
    {τ' : Frame L k z'} {v : I → Γ(T.left, ⊤)} (hv : ∀ i, IsValueAt A L k (t i) z τ (v i))
    (hv' : ∀ i, IsValueAt A L k (t i) z' τ' (v i)) {T' : Over S} (h : T' ⟶ T)
    (H : Submodule.span Γ(T'.left, ⊤) (Set.range fun i => pullM A L k h (SecM.ofSec A (t i))) = ⊤)
    {σ : Frame L k (h ≫ z)} {σ' : Frame L k (h ≫ z')}
    (hσ : ∀ y J, Good L y J → val σ (𝟙 T'.left) y J = val τ h.left y J)
    (hσ' : ∀ y J, Good L y J → val σ' (𝟙 T'.left) y J = val τ' h.left y J)
    {w : LB.Sec (LPow A L k T')} {a a' : Γ(T'.left, ⊤)} (ha : IsValueAt A L k w (h ≫ z) σ a)
    (ha' : IsValueAt A L k w (h ≫ z') σ' a') : a = a' := by sorry
