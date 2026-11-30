-- Prove2me | Theorems.hex_a7.hex_5a.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply
-- name    : GroundTheory.Global.finiteAdeleSingleAdd_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:12:12.400276+00:00
-- url     : https://prove2.me/theorems/a75a1d75-af6d-5cde-b527-6060afc01bd1
-- title:
--   Global: finite Adele Single Add apply
-- statement:
--   The Global construction uses the finite Adele Single Add apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L26-L28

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
open Classical

theorem GroundTheory.Global.finiteAdeleSingleAdd_apply (v u : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finiteAdeleSingleAdd v x u =
      Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v x u := by sorry
