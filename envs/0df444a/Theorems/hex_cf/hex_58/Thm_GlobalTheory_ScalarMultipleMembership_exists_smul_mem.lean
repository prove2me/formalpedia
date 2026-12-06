-- Prove2me | Theorems.hex_cf.hex_58.Thm_GlobalTheory_ScalarMultipleMembership_exists_smul_mem
-- name    : GlobalTheory.ScalarMultipleMembership.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:48:30.727033+00:00
-- url     : https://prove2.me/theorems/cf586c9e-f2c6-52be-ad6a-76c730b3f5e5
-- title:
--   Scalar Multiple Membership: exists smul mem
-- statement:
--   The Scalar Multiple Membership construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsFurther.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsFurther.lean#L5-L36

import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsFurther
import Theorems.hex_25.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_exists_smul_mem
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_1a.hex_bb.Thm_GlobalTheory_ExtensionResolution_exists_smul_mem
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ScalarMultipleMembership

theorem GlobalTheory.ScalarMultipleMembership.exists_smul_mem {Ks WL : Type} [Field Ks] [NumberField Ks] [AddCommGroup WL] [Module Ks WL]
    [Module (NumberField.RingOfIntegers Ks) WL]
    [IsScalarTower (NumberField.RingOfIntegers Ks) Ks WL]
    (M : Submodule (NumberField.RingOfIntegers Ks) WL) (x : WL)
    (hx : x ∈ Submodule.span Ks (M : Set WL)) :
    ∃ a : NumberField.RingOfIntegers Ks, a ≠ 0 ∧ a • x ∈ M := by sorry
