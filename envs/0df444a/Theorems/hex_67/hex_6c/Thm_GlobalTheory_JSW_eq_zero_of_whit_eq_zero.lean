-- Prove2me | Theorems.hex_67.hex_6c.Thm_GlobalTheory_JSW_eq_zero_of_whit_eq_zero
-- name    : GlobalTheory.JSW.eq_zero_of_whit_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:39.385935+00:00
-- url     : https://prove2.me/theorems/676c4f48-d21a-5545-b2d0-93f5b1f42f0d
-- title:
--   JSW: eq zero of whit eq zero
-- statement:
--   The JSW construction uses the eq zero of whit eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormEqZeroOfWhittakerVanishing.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormEqZeroOfWhittakerVanishing.lean#L11-L35

import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_86.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuousStatement
import Definitions.hex_f4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZeroStatement
import Definitions.hex_16.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroup
import Definitions.hex_aa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.eq_zero_of_whit_eq_zero : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a),
    IsCuspForm φ → (∀ g, GlobalTheory.JSW.whit φ.1 g = 0) → φ = 0 := by sorry
