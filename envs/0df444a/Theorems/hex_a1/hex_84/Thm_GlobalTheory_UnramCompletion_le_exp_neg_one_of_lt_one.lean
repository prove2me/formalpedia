-- Prove2me | Theorems.hex_a1.hex_84.Thm_GlobalTheory_UnramCompletion_le_exp_neg_one_of_lt_one
-- name    : GlobalTheory.UnramCompletion.le_exp_neg_one_of_lt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:17:35.453153+00:00
-- url     : https://prove2.me/theorems/a18400bf-0764-5e3c-888d-7b136850b1c9
-- title:
--   Unram Completion: le exp neg one of lt one
-- statement:
--   The Unram Completion construction uses the le exp neg one of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDvrFrobeniusLift.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDvrFrobeniusLift.lean#L36-L42

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open GlobalTheory GlobalTheory.UnramCompletion
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.UnramCompletion.le_exp_neg_one_of_lt_one {γ : ℤᵐ⁰} (h : γ < 1) : γ ≤ exp (-((1 : ℕ) : ℤ)) := by sorry
