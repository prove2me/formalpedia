-- Prove2me | Theorems.hex_65.hex_15.Thm_GroundTheory_Global_continuous_infinitePlaceIncl
-- name    : GroundTheory.Global.continuous_infinitePlaceIncl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:52.926879+00:00
-- url     : https://prove2.me/theorems/65154017-1ff9-5d1a-b680-cc657bd98fc7
-- title:
--   Global: continuous infinite Place Incl
-- statement:
--   The Global construction uses the continuous infinite Place Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L111-L115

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

theorem GroundTheory.Global.continuous_infinitePlaceIncl (w : InfinitePlace K) :
    Continuous (infinitePlaceIncl (K := K) w) := by sorry
