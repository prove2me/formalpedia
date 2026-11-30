-- Prove2me | Theorems.hex_ba.hex_34.Thm_GroundTheory_Global_finite_mulSupport_localAdelicChar
-- name    : GroundTheory.Global.finite_mulSupport_localAdelicChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:11.730155+00:00
-- url     : https://prove2.me/theorems/ba34cb1c-e818-52b3-9147-f259e33bad0b
-- title:
--   Global: finite mul Support local Adelic Char
-- statement:
--   The Global construction uses the finite mul Support local Adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L290-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L290-L293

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

theorem GroundTheory.Global.finite_mulSupport_localAdelicChar (x : 𝔸[K]) :
    (Function.mulSupport fun v => localAdelicChar K v (x.2 v)).Finite := by sorry
