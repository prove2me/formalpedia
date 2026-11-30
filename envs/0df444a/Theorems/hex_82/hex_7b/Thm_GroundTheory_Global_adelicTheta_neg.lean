-- Prove2me | Theorems.hex_82.hex_7b.Thm_GroundTheory_Global_adelicTheta_neg
-- name    : GroundTheory.Global.adelicTheta_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:45:26.197712+00:00
-- url     : https://prove2.me/theorems/827b6188-f419-53f5-95f4-cffd4afc3aca
-- title:
--   Global: adelic Theta neg
-- statement:
--   The Global construction uses the adelic Theta neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L34-L40

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.adelicTheta_neg (F : 𝔸[K] → ℂ) (a : IdeleGroup K) :
    adelicTheta (fun x ↦ F (-x)) a = adelicTheta F a := by sorry
