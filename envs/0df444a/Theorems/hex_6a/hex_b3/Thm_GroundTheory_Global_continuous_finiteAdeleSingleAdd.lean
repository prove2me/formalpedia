-- Prove2me | Theorems.hex_6a.hex_b3.Thm_GroundTheory_Global_continuous_finiteAdeleSingleAdd
-- name    : GroundTheory.Global.continuous_finiteAdeleSingleAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:46.982673+00:00
-- url     : https://prove2.me/theorems/6ab3f6db-660c-5082-888f-e8fa322f7684
-- title:
--   Global: continuous finite Adele Single Add
-- statement:
--   The Global construction uses the continuous finite Adele Single Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L43-L59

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

theorem GroundTheory.Global.continuous_finiteAdeleSingleAdd (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (finiteAdeleSingleAdd (K := K) v) := by sorry
