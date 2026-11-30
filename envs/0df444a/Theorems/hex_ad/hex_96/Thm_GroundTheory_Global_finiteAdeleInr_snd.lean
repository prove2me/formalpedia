-- Prove2me | Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
-- name    : GroundTheory.Global.finiteAdeleInr_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:08:05.005961+00:00
-- url     : https://prove2.me/theorems/ad964523-fc38-4356-9eda-690f6829dd6e
-- title:
--   Global: finite Adele Inr snd
-- statement:
--   The Global construction uses the finite Adele Inr snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L68-L69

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

theorem GroundTheory.Global.finiteAdeleInr_snd (a : FiniteAdeleRing (𝓞 K) K) : (finiteAdeleInr a).2 = a := by sorry

attribute [defeq] GroundTheory.Global.finiteAdeleInr_snd
