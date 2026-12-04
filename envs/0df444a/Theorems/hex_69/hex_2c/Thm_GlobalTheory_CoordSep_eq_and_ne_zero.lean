-- Prove2me | Theorems.hex_69.hex_2c.Thm_GlobalTheory_CoordSep_eq_and_ne_zero
-- name    : GlobalTheory.CoordSep.eq_and_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:45:27.28058+00:00
-- url     : https://prove2.me/theorems/692c3da9-a660-588d-8d59-8181fb8832c0
-- title:
--   Coord Sep: eq and ne zero
-- statement:
--   The Coord Sep construction uses the eq and ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaCoordinatesExistUniqueSeparatePoints.lean#L350-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaCoordinatesExistUniqueSeparatePoints.lean#L350-L359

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
variable {S : Scheme.{0}} (P : PolAV S) {T : Over S}
variable {P}
variable (hLaw : Laws) {K : Type} [Field K] [IsAlgClosed K] [IsLocallyNoetherian S] (s : Sp K ⟶ S)
include hLaw

theorem GlobalTheory.CoordSep.eq_and_ne_zero {k : ℕ} (hk : 3 ≤ k) (hK : (k : K) ≠ 0) {a : ℤ} (ha : a = (k ^ 2 : ℕ)) {I : Type}
    {x : I → (Over.mk s ⟶ P.A)} (hx : ∀ y : Over.mk s ⟶ P.A, y ^ k ^ 2 = 1 → ∃ i, x i = y)
    {t : I → LB.Sec (LPow P.A P.L a (Over.mk s))} (H : IsThetaFam P k a x t)
    {z z' : Over.mk s ⟶ P.A} {τ : Frame P.L a z} {τ' : Frame P.L a z'} (hτ : τ.IsGen) (hτ' : τ'.IsGen)
    {v : I → Γ((Over.mk s).left, ⊤)} (hv : ∀ i, IsValueAt P.A P.L a (t i) z τ (v i))
    (hv' : ∀ i, IsValueAt P.A P.L a (t i) z' τ' (v i)) : z = z' ∧ ¬ ∀ i, v i = 0 := by sorry
