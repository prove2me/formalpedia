-- Prove2me | Theorems.hex_5d.hex_7c.Thm_GlobalTheory_FNRecip_main
-- name    : GlobalTheory.FNRecip.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:20.616478+00:00
-- url     : https://prove2.me/theorems/5d7c61ce-c485-4880-927a-0c7bc32c0d5f
-- title:
--   FNRecip: main
-- statement:
--   The FNRecip construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShimuraReciprocityModularFunctionFractionField.lean#L18-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShimuraReciprocityModularFunctionFractionField.lean#L18-L52

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_ab.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoDiagConjCongruenceLiftLevelStatement
import Definitions.hex_17.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReciprocityLargeLevelStatement
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldSlRightActionStatement
import Definitions.hex_8b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisExponentRootOfUnityExpTwoPiIStatement
import Definitions.hex_f8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpTwoPiIRatInFieldRootsOfUnityPropertiesStatement
import Definitions.hex_10.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShimuraReciprocityModularFunctionFractionField
import Theorems.hex_b4.hex_99.Thm_GlobalTheory_FNConj_main
import Theorems.hex_70.hex_71.Thm_GlobalTheory_FNRoots_main
import Theorems.hex_46.hex_7b.Thm_GlobalTheory_FN_WpSep_main
import Theorems.hex_f6.hex_d5.Thm_GlobalTheory_TauSmul_main
import Theorems.hex_0c.hex_96.Thm_GlobalTheory_WpFamGL_main
import Theorems.hex_9c.hex_0a.Thm_GlobalTheory_WpFam_AddCharZMod_main
import Theorems.hex_15.hex_09.Thm_GlobalTheory_WpFam_CoeffConj_main
import Theorems.hex_95.hex_60.Thm_GlobalTheory_WpFam_DerivExpansion_main
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_WpFam_ExpP_main
import Theorems.hex_b0.hex_fa.Thm_GlobalTheory_WpFam_ExpansionB_main
import Theorems.hex_c0.hex_8b.Thm_GlobalTheory_WpFam_RowsSummed_main
import Theorems.hex_4a.hex_87.Thm_GlobalTheory_WpFam_TorsMem_main
import Theorems.hex_f9.hex_27.Thm_GlobalTheory_ZetaExp_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FNRecip

theorem GlobalTheory.FNRecip.main : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε) (M : ℕ) (f : T.K), 0 < M → (∀ γ ∈ CongruenceSubgroup.Gamma M, T.sl (ofSL γ) f = f) → ∀ ζ : Ω, IsPrimitiveRoot ζ M → ∀ (s : Ω ≃ₐ[ℚ] Ω) (d : ℤ), s ζ = ζ ^ d → ∀ γ γ' : SL(2, ℤ), Cong M d γ γ' → T.gal s (T.sl (ofSL γ) f) = T.sl (ofSL γ') (T.gal s f) := by sorry
