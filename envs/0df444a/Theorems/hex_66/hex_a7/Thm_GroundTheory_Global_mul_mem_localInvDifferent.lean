-- Prove2me | Theorems.hex_66.hex_a7.Thm_GroundTheory_Global_mul_mem_localInvDifferent
-- name    : GroundTheory.Global.mul_mem_localInvDifferent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:38.448965+00:00
-- url     : https://prove2.me/theorems/66a79fc9-5f5e-50c9-8099-b436873e3815
-- title:
--   Global: mul mem local Inv Different
-- statement:
--   The Global construction uses the mul mem local Inv Different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L124-L129

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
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
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Global.mul_mem_localInvDifferent {v : HeightOneSpectrum (𝓞 K)} {a x : v.adicCompletion K}
    (ha : a ∈ v.adicCompletionIntegers K) (hx : x ∈ localInvDifferent v) :
    a * x ∈ localInvDifferent v := by sorry
