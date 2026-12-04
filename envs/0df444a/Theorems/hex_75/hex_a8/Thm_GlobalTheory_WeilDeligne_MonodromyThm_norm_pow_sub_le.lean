-- Prove2me | Theorems.hex_75.hex_a8.Thm_GlobalTheory_WeilDeligne_MonodromyThm_norm_pow_sub_le
-- name    : GlobalTheory.WeilDeligne.MonodromyThm.norm_pow_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:45:12.454671+00:00
-- url     : https://prove2.me/theorems/75a8b50e-cdf5-5345-ac65-cf7249525230
-- title:
--   Monodromy Thm: norm pow sub le
-- statement:
--   The Monodromy Thm construction uses the norm pow sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L112-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L112-L132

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

theorem GlobalTheory.WeilDeligne.MonodromyThm.norm_pow_sub_le {X : Matrix n n K} {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hX : ∀ i j, ‖X i j‖ ≤ c) (m : ℕ) :
    ∀ i j, ‖((1 + X) ^ m - 1 - (m : K) • X) i j‖ ≤ c * c := by sorry
