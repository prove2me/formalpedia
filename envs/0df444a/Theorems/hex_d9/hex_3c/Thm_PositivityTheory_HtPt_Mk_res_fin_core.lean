-- Prove2me | Theorems.hex_d9.hex_3c.Thm_PositivityTheory_HtPt_Mk_res_fin_core
-- name    : PositivityTheory.HtPt.Mk.res_fin_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:08:58.472234+00:00
-- url     : https://prove2.me/theorems/d93cff08-493c-54ac-a147-fab0c21b6703
-- title:
--   Mk: res fin core
-- statement:
--   The Mk construction uses the res fin core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ResFiniteOpenBtOrder.lean#L97-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ResFiniteOpenBtOrder.lean#L97-L144

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_8a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHomStatement
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_60.hex_51.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ResFiniteOpenBtOrder
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_exists_base_change_group

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
variable (hE : type_of% @GlobalTheory.T.exists_base_change_group)
include hE
variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {T : Type} [CommGroup T] [Finite T]

theorem PositivityTheory.HtPt.Mk.res_fin_core (Γ : QFGroup R T) {H : Type} [CommGroup H] [Finite H] (Γ₁ : QFGroup R H) (a : Γ₁.G ⟶ Γ.G)
    (hmul : ∀ (S : Over (Spec (CommRingCat.of R))) (x y : S ⟶ Γ₁.G), (x * y) ≫ a = (x ≫ a) * (y ≫ a))
    (α : H →* T) (hα : ∀ h, Γ₁.pt h ≫ a = Γ.pt (α h)) (hcl : IsClosedImmersion a.left) (U : Γ.G.left.Opens)
    (hU : Γ.IsFinOpenSub U) : Γ₁.IsFinOpenSub (a.left ⁻¹ᵁ U) ∧ resOrder α (Γ.btOrder ⊤) = Γ₁.btOrder ⊤ := by sorry
