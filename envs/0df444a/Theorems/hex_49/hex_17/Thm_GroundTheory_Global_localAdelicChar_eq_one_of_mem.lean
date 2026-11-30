-- Prove2me | Theorems.hex_49.hex_17.Thm_GroundTheory_Global_localAdelicChar_eq_one_of_mem
-- name    : GroundTheory.Global.localAdelicChar_eq_one_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:15:22.278547+00:00
-- url     : https://prove2.me/theorems/491700ef-cb24-4c9b-b35c-fb8d4cdaa9a9
-- title:
--   Global: local Adelic Char eq one of mem
-- statement:
--   The Global construction uses the local Adelic Char eq one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L205-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L205-L215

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

theorem GroundTheory.Global.localAdelicChar_eq_one_of_mem {v : HeightOneSpectrum (𝓞 K)} {y : v.adicCompletion K}
    (hy : y ∈ localInvDifferent v) : localAdelicChar K v y = 1 := by sorry
