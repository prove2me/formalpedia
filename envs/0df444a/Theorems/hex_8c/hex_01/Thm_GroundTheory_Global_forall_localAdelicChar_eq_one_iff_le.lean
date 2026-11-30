-- Prove2me | Theorems.hex_8c.hex_01.Thm_GroundTheory_Global_forall_localAdelicChar_eq_one_iff_le
-- name    : GroundTheory.Global.forall_localAdelicChar_eq_one_iff_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:12.433798+00:00
-- url     : https://prove2.me/theorems/8c01142b-e707-5580-b6ce-b82245548313
-- title:
--   Global: forall local Adelic Char eq one iff le
-- statement:
--   The Global construction uses the forall local Adelic Char eq one iff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L283-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L283-L288

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.forall_localAdelicChar_eq_one_iff_le (v : HeightOneSpectrum (𝓞 K))
    (M : AddSubgroup (v.adicCompletion K))
    (hM : ∀ a ∈ v.adicCompletionIntegers K, ∀ x ∈ M, a * x ∈ M) :
    (∀ x ∈ M, localAdelicChar K v x = 1) ↔ M ≤ localInvDifferent v := by sorry
