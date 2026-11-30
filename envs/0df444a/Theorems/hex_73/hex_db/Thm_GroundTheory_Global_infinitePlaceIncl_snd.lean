-- Prove2me | Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
-- name    : GroundTheory.Global.infinitePlaceIncl_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:08:21.822872+00:00
-- url     : https://prove2.me/theorems/73db9844-d9c0-4345-850b-fc919803390a
-- title:
--   Global: infinite Place Incl snd
-- statement:
--   The Global construction uses the infinite Place Incl snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L92-L93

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

theorem GroundTheory.Global.infinitePlaceIncl_snd (w : InfinitePlace K) (z : w.Completion) :
    (infinitePlaceIncl w z).2 = 0 := by sorry

attribute [defeq] GroundTheory.Global.infinitePlaceIncl_snd
