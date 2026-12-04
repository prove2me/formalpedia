-- Prove2me | Theorems.hex_c3.hex_f6.Thm_GroundTheory_Global_tateZeta_eq_globalZeta
-- name    : GroundTheory.Global.tateZeta_eq_globalZeta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:03:02.100318+00:00
-- url     : https://prove2.me/theorems/c3f66ee8-a16a-53ba-bab8-292a01abefb1
-- title:
--   Global: tate Zeta eq global Zeta
-- statement:
--   The Global construction uses the tate Zeta eq global Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L337-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L337-L339

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.tateZeta_eq_globalZeta {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) (χ : HeckeCharacter K)
    {s : ℂ} (hs : 1 < s.re) : tateZeta F χ s = globalZeta F χ s := by sorry
