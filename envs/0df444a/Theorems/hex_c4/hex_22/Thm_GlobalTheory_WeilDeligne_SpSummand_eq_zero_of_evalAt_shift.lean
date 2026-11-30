-- Prove2me | Theorems.hex_c4.hex_22.Thm_GlobalTheory_WeilDeligne_SpSummand_eq_zero_of_evalAt_shift
-- name    : GlobalTheory.WeilDeligne.SpSummand.eq_zero_of_evalAt_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:13:05.619773+00:00
-- url     : https://prove2.me/theorems/c4221341-d15d-5ecd-b056-0083866257d6
-- title:
--   Sp Summand: eq zero of eval At shift
-- statement:
--   The Sp Summand construction uses the eq zero of eval At shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L59-L71

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.WeilDeligne.SpSummand.eq_zero_of_evalAt_shift (k : ℕ) (x : V ⊗[ℂ] (Fin (k + 1) → ℂ))
    (hx : evalAt ⟨k, by omega⟩ (LinearMap.lTensor V (shiftEnd (k + 1) ^ k) x) = 0) :
    LinearMap.lTensor V (shiftEnd (k + 1) ^ k) x = 0 := by sorry
