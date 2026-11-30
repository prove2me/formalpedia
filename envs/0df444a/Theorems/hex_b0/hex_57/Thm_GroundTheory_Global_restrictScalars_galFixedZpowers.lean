-- Prove2me | Theorems.hex_b0.hex_57.Thm_GroundTheory_Global_restrictScalars_galFixedZpowers
-- name    : GroundTheory.Global.restrictScalars_galFixedZpowers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:44.888385+00:00
-- url     : https://prove2.me/theorems/b05715a7-b298-5f1a-9a51-08da73337b15
-- title:
--   Global: restrict Scalars gal Fixed Zpowers
-- statement:
--   The Global construction uses the restrict Scalars gal Fixed Zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L32-L34

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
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
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
omit [IsGalois K L]

theorem GroundTheory.Global.restrictScalars_galFixedZpowers (σ : Gal(L/K)) :
    (galFixedZpowers σ).restrictScalars K = σ := by sorry
