-- Prove2me | Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
-- name    : GroundTheory.Global.finiteAdeleSingleAdd_apply_of_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:09:20.813612+00:00
-- url     : https://prove2.me/theorems/678e68a7-710f-599d-881b-e6bc8bdc981c
-- title:
--   Global: finite Adele Single Add apply of ne
-- statement:
--   The Global construction uses the finite Adele Single Add apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L37-L41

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

theorem GroundTheory.Global.finiteAdeleSingleAdd_apply_of_ne {v u : HeightOneSpectrum (𝓞 K)} (h : u ≠ v)
    (x : v.adicCompletion K) : finiteAdeleSingleAdd v x u = 0 := by sorry
