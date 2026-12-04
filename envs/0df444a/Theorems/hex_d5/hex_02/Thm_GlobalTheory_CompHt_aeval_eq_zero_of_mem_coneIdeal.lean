-- Prove2me | Theorems.hex_d5.hex_02.Thm_GlobalTheory_CompHt_aeval_eq_zero_of_mem_coneIdeal
-- name    : GlobalTheory.CompHt.aeval_eq_zero_of_mem_coneIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:14.06022+00:00
-- url     : https://prove2.me/theorems/d5027b5a-a5e1-517c-828b-272269ef2797
-- title:
--   Comp Ht: aeval eq zero of mem cone Ideal
-- statement:
--   The Comp Ht construction uses the aeval eq zero of mem cone Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L67-L70

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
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
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}

theorem GlobalTheory.CompHt.aeval_eq_zero_of_mem_coneIdeal {y : Fin N → Ω} {g : MvPolynomial (Fin N) K} (hg : g ∈ coneIdeal K y) :
    aeval y g = 0 := by sorry
