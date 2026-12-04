-- Prove2me | Theorems.hex_ca.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_BT_LateralTheory_exists_pt_of_section
-- name    : GlobalTheory.CompanionTheory.Ar.BT.LateralTheory.exists_pt_of_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:19.562774+00:00
-- url     : https://prove2.me/theorems/ca399b8e-c1fb-504f-8dba-8a46295af58f
-- title:
--   Lateral Theory: exists pt of section
-- statement:
--   The Lateral Theory construction uses the exists pt of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFinitePartMulConstant.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFinitePartMulConstant.lean#L86-L104

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_6c.hex_48.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProjectiveUnramifiedQuotient
import Definitions.hex_73.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HenselianQuasiFiniteFinitePartStatement
import Definitions.hex_3e.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFiniteStatement
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_ce.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqBtOrderTopStatement
import Definitions.hex_21.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrderStatement
import Definitions.hex_98.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderTranslationInvariantStatement
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_04.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFinitePartMulConstant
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.LateralTheory
variable {V : Type} [CommRing V] [IsDomain V] {T : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.BT.LateralTheory.exists_pt_of_section (Γ : QFGroup V T) (σ : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ Γ.G) :
    ∃ t, toUnit (genPt V) ≫ σ = Γ.pt t := by sorry
