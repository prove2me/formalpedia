-- Prove2me | Theorems.hex_5a.hex_21.Thm_GlobalTheory_CrysConn_isBC_of_lift
-- name    : GlobalTheory.CrysConn.isBC_of_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:43.118769+00:00
-- url     : https://prove2.me/theorems/5a21a599-34df-59ee-b992-16a67aff2e78
-- title:
--   Crys Conn: is BC of lift
-- statement:
--   The Crys Conn construction uses the is BC of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsUniqueIsConnOfLift.lean#L400-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsUniqueIsConnOfLift.lean#L400-L428

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory AlgebraicGeometry DividedPowers TensorProduct TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CrysConn
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}
variable (M : Type) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  {M' : Type} [AddCommGroup M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
variable {M}
variable {T T' : Type} [CommRing T] [Algebra T R] [Module T M] [IsScalarTower T R M]
  [CommRing T'] [Algebra T' R'] [Module T' M'] [IsScalarTower T' R' M']
open GlobalTheory.Published
variable {R₀ R₀' : Type} [CommRing R₀] [CommRing R₀'] {κ : DividedPowers I} {κ' : DividedPowers I'}
  {π : R →+* R₀} {π' : R' →+* R₀'} {A₀ : Over (Sp R₀)} [GrpObj A₀] {A₀' : Over (Sp R₀')} [GrpObj A₀']
  {A : Over (Sp R)} [GrpObj A] {i : A₀.left ⟶ A.left} {g : ℕ}

theorem GlobalTheory.CrysConn.isBC_of_lift [Algebra R R'] (H : AbelianDeRham) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (hκ : IsNilDP κ) (hπ : Function.Surjective π) (hI : RingHom.ker π = I)
    (h : IsGrpPullback A₀ A (spMap π) i) (hκ' : IsNilDP κ') (hπ' : Function.Surjective π')
    (hI' : RingHom.ker π' = I') {b : Sp R₀' ⟶ Sp R₀} {φ : A₀'.left ⟶ A₀.left}
    (m : GrpMor κ (spMap π) A₀ κ' (spMap π') A₀' (algebraMap R R') b φ) (hφ : IsGrpPullback A₀' A₀ b φ) :
    m.IsBC := by sorry
