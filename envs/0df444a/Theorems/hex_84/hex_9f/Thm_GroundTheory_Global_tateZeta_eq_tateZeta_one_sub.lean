-- Prove2me | Theorems.hex_84.hex_9f.Thm_GroundTheory_Global_tateZeta_eq_tateZeta_one_sub
-- name    : GroundTheory.Global.tateZeta_eq_tateZeta_one_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:22.417412+00:00
-- url     : https://prove2.me/theorems/849ffddb-8bf5-5563-b5d1-55d24e669d41
-- title:
--   Global: tate Zeta eq tate Zeta one sub
-- statement:
--   The Global construction uses the tate Zeta eq tate Zeta one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L341-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L341-L346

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

theorem GroundTheory.Global.tateZeta_eq_tateZeta_one_sub {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (s : ℂ) :
    tateZeta F χ s = tateZeta (adelicFourier K F) χ⁻¹ (1 - s) := by sorry
