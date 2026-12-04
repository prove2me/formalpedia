-- Prove2me | Theorems.hex_91.hex_bf.Thm_GlobalTheory_GenericCentre_isCombAtG_map
-- name    : GlobalTheory.GenericCentre.isCombAtG_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:23:44.77784+00:00
-- url     : https://prove2.me/theorems/91bfd7c6-0e8b-5224-9d6d-000db44ef865
-- title:
--   Generic Centre: is Comb At G map
-- statement:
--   The Generic Centre construction uses the is Comb At G map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueFactor.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueFactor.lean#L37-L51

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_f6.hex_ae.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtPtUnique
import Definitions.hex_0b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLiftingStatement
import Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrResidueTranscendenceStatement
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsEigenBasis
import Definitions.hex_6c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFrameExtensionExists
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvrStatement
import Definitions.hex_a4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFactor
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_EigenReduction_isCombAtG_map
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.GenericCentre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj

theorem GlobalTheory.GenericCentre.isCombAtG_map {X : Scheme.{0}} (t : SAB H X) {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {x : Sp S ⟶ X} {m : ℕ} {v : Fin m → (Sp (DualNumber S) ⟶ t.G.left)} {a : Fin m → S}
    {w : Sp (DualNumber S) ⟶ t.G.left} (h : IsCombAtG t x v a w) :
    IsCombAtG t (spMap φ ≫ x) (fun i => spMap (dualMap φ) ≫ v i) (fun i => φ (a i)) (spMap (dualMap φ) ≫ w) := by sorry
