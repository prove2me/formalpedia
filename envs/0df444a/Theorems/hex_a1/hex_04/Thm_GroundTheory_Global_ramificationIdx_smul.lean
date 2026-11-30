-- Prove2me | Theorems.hex_a1.hex_04.Thm_GroundTheory_Global_ramificationIdx_smul
-- name    : GroundTheory.Global.ramificationIdx_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:32:29.787095+00:00
-- url     : https://prove2.me/theorems/a104eafd-ad4b-4754-820e-ebae7718f4fb
-- title:
--   Global: ramification Idx smul
-- statement:
--   The Global construction uses the ramification Idx smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevFrobenius.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevFrobenius.lean#L28-L34

import Mathlib
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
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
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L]

theorem GroundTheory.Global.ramificationIdx_smul (τ : Gal(L/F)) (w : HeightOneSpectrum (𝓞 L)) :
    (τ • w).asIdeal.ramificationIdx (𝓞 F) = w.asIdeal.ramificationIdx (𝓞 F) := by sorry
