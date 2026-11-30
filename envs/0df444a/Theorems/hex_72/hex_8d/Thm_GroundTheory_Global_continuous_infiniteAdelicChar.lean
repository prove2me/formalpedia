-- Prove2me | Theorems.hex_72.hex_8d.Thm_GroundTheory_Global_continuous_infiniteAdelicChar
-- name    : GroundTheory.Global.continuous_infiniteAdelicChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:23.871941+00:00
-- url     : https://prove2.me/theorems/728ddf7e-14d3-5cdb-a6d1-f18b75d2f19a
-- title:
--   Global: continuous infinite Adelic Char
-- statement:
--   The Global construction uses the continuous infinite Adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L137-L139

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

theorem GroundTheory.Global.continuous_infiniteAdelicChar (w : InfinitePlace K) :
    Continuous (infiniteAdelicChar K w) := by sorry
