-- Prove2me | Theorems.hex_84.hex_fa.Thm_P2M_UpperTheory_V_Af_RepIso_symm__bcaf8c9fe1ad
-- name    : P2M_UpperTheory_V_Af_RepIso_symm__bcaf8c9fe1ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:17:43.356648+00:00
-- url     : https://prove2.me/theorems/84fadacc-3b48-572a-ae35-aac113d45755
-- title:
--   P2 M Upper Theory V Af Rep Iso symm  bcaf8c9fe1ad: P2 M Upper Theory V Af Rep Iso symm  bcaf8c9fe1ad
-- statement:
--   The P2 M Upper Theory V Af Rep Iso symm  bcaf8c9fe1ad construction uses the P2 M Upper Theory V Af Rep Iso symm  bcaf8c9fe1ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/LevelIso.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/LevelIso.lean#L20-L22

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_dd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariantStatement
import Definitions.hex_ec.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecOfRecLiteralStatement
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_24.hex_44.Thm_P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_symm__3b7868206d2b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ} {r r' : Γ →* GL (Fin n) k}

theorem P2M_UpperTheory_V_Af_RepIso_symm__bcaf8c9fe1ad (h : RepIso r r') : RepIso r' r := by sorry

alias «UpperTheory».«V».«Af».«RepIso».«symm'» := P2M_UpperTheory_V_Af_RepIso_symm__bcaf8c9fe1ad
