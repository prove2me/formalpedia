-- Prove2me | Theorems.hex_c6.hex_9d.Thm_P2M_GlobalTheory_BiextSym_val_pull__289846acbbfe
-- name    : P2M_GlobalTheory_BiextSym_val_pull__289846acbbfe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T16:50:58.781002+00:00
-- url     : https://prove2.me/theorems/c69d9c63-bfd7-59be-801b-de245130b17a
-- title:
--   P2 M Global Theory Biext Sym val pull  289846acbbfe: P2 M Global Theory Biext Sym val pull  289846acbbfe
-- statement:
--   The P2 M Global Theory Biext Sym val pull  289846acbbfe construction uses the P2 M Global Theory Biext Sym val pull  289846acbbfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BiextensionSecondLawProduct.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BiextensionSecondLawProduct.lean#L100-L105

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BiextSym
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]

theorem P2M_GlobalTheory_BiextSym_val_pull__289846acbbfe {X : Scheme.{0}} {P : LB X} {K : Type} [Fintype K] {B C D : Over S}
    {φ : K → ((B ⊗ C ⊗ D).left ⟶ X)} {ε : K → ℤ} (u : LB.Gen (LB.LinComb P φ ε)) {T T' : Over S} (ρ : T' ⟶ T)
    {z : T'.left} {J} (hJ : Good P z J) (a : T ⟶ B) (b : T ⟶ C) (c : T ⟶ D) :
    val (LB.pullGen P φ ε u (lift a (lift b c)).left) ρ.left z J =
      val u (lift (ρ ≫ a) (lift (ρ ≫ b) (ρ ≫ c))).left z J := by sorry

alias «GlobalTheory».«BiextSym».«val_pull₃» := P2M_GlobalTheory_BiextSym_val_pull__289846acbbfe
