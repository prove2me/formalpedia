-- Prove2me | Theorems.hex_6f.hex_1f.Thm_GlobalTheory_T_cusp_form_eq_zero_of_whittaker_vanishing
-- name    : GlobalTheory.T.cusp_form_eq_zero_of_whittaker_vanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:32:59.54288+00:00
-- url     : https://prove2.me/theorems/6f1f9e81-6452-520b-bb77-1ba07892d678
-- title:
--   T: cusp form eq zero of whittaker vanishing
-- statement:
--   The T construction uses the cusp form eq zero of whittaker vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormEqZeroOfWhittakerVanishingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormEqZeroOfWhittakerVanishingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_aa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishing
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cusp_form_eq_zero_of_whittaker_vanishing : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsCuspForm φ → (∀ g, GlobalTheory.JSW.whit φ.1 g = 0) → φ = 0 := by sorry
