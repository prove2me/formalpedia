-- Prove2me | Theorems.hex_58.hex_1d.Thm_GlobalTheory_BCT_StabDenom_exists_denom
-- name    : GlobalTheory.BCT.StabDenom.exists_denom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:00:38.845669+00:00
-- url     : https://prove2.me/theorems/581db11a-274b-51bd-a0d5-5c36395cfee7
-- title:
--   Stab Denom: exists denom
-- statement:
--   The Stab Denom construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedDenominatorDefiniteUnitaryConjugate.lean#L31-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedDenominatorDefiniteUnitaryConjugate.lean#L31-L74

import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_91.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactDefiniteUnitaryRestrictedProduct
import Definitions.hex_fd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorCompactFiniteAdeles
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorDefiniteUnitaryConjugate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_23.hex_de.Thm_GlobalTheory_AdelicApprox_exists_denom
import Theorems.hex_32.hex_e5.Thm_GlobalTheory_CompletedLatticeFinite_exists_denom
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_65.Thm_GlobalTheory_ThetaStab_exists_denom
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0b.hex_e4.Thm_PI_InvTopW_exists_denom
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StabDenom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.StabDenom.exists_denom : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ x : finU E n, ∃ d : ℕ, 0 < d ∧ ∀ g : finU E n, (∀ w ∈ S, cLoc w ((x⁻¹ * g * x : finU E n) : UA E n) ∈ GlobalTheory.LFun.KGL w n) → ∀ (w : Pl E) (i j : Fin n), (d : w.adicCompletion E) * (cLoc w (g : UA E n)).val i j ∈ w.adicCompletionIntegers E := by sorry
