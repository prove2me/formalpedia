-- Prove2me | Theorems.hex_b3.hex_33.Thm_GlobalTheory_WeilDeligne_MonodromyThm_eq_one_of_pow_near
-- name    : GlobalTheory.WeilDeligne.MonodromyThm.eq_one_of_pow_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:42:42.51431+00:00
-- url     : https://prove2.me/theorems/b3332b2b-97c3-543e-8139-8b74eb92e65a
-- title:
--   Monodromy Thm: eq one of pow near
-- statement:
--   The Monodromy Thm construction uses the eq one of pow near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L134-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L134-L156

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
variable {K n : Type*} [NormedField K] [IsUltrametricDist K] [Fintype n] [DecidableEq n]

theorem GlobalTheory.WeilDeligne.MonodromyThm.eq_one_of_pow_near {M : Matrix n n K} (hM : ∀ i j, ‖(M - 1) i j‖ < 1)
    (h : ∀ ε > (0 : ℝ), ∃ m : ℕ, ‖(m : K)‖ = 1 ∧ ∀ i j, ‖(M ^ m - 1) i j‖ < ε) : M = 1 := by sorry
