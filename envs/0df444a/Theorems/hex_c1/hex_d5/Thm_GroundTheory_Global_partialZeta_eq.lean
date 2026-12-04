-- Prove2me | Theorems.hex_c1.hex_d5.Thm_GroundTheory_Global_partialZeta_eq
-- name    : GroundTheory.Global.partialZeta_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:45.811132+00:00
-- url     : https://prove2.me/theorems/c1d53d92-6749-5242-a6d9-07e670ac6675
-- title:
--   Global: partial Zeta eq
-- statement:
--   The Global construction uses the partial Zeta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L151-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L151-L169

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

theorem GroundTheory.Global.partialZeta_eq (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (t : {r : ℝ // 0 < r}) :
    partialZeta w F χ t =
      (χ.toIdele (moduleSection w t) : ℂ) * (thetaIntegral w F χ t - thetaConstant F χ) := by sorry
