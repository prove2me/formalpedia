-- Prove2me | Theorems.hex_97.hex_0b.Thm_GroundTheory_Global_forall_localAdelicChar_mul_eq_one_iff
-- name    : GroundTheory.Global.forall_localAdelicChar_mul_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:53:01.72424+00:00
-- url     : https://prove2.me/theorems/970b975a-8ccb-52d4-9247-72417066dffe
-- title:
--   Global: forall local Adelic Char mul eq one iff
-- statement:
--   The Global construction uses the forall local Adelic Char mul eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L245-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L245-L281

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

theorem GroundTheory.Global.forall_localAdelicChar_mul_eq_one_iff (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    (∀ a ∈ v.adicCompletionIntegers K, localAdelicChar K v (a * x) = 1) ↔
      x ∈ localInvDifferent v := by sorry
