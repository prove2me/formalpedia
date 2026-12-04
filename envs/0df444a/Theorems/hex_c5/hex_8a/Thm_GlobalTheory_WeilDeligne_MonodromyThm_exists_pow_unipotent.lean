-- Prove2me | Theorems.hex_c5.hex_8a.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_pow_unipotent
-- name    : GlobalTheory.WeilDeligne.MonodromyThm.exists_pow_unipotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:15.171393+00:00
-- url     : https://prove2.me/theorems/c58aebab-f3ea-527c-b8cb-bdf6a9ff03bf
-- title:
--   Monodromy Thm: exists pow unipotent
-- statement:
--   The Monodromy Thm construction uses the exists pow unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L53-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L53-L98

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open GlobalTheory.WeilDeligne.MonodromyThm

theorem GlobalTheory.WeilDeligne.MonodromyThm.exists_pow_unipotent {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]
    {P M : GL n K} {q : ℕ} (hq : 1 < q) (hPM : P * M * P⁻¹ = M ^ q) :
    ∃ d, 0 < d ∧ IsNilpotent (((M ^ d : GL n K) : Matrix n n K) - 1) := by sorry
