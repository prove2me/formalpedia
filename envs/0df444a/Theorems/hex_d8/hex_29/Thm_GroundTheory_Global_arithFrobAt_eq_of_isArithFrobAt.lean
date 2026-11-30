-- Prove2me | Theorems.hex_d8.hex_29.Thm_GroundTheory_Global_arithFrobAt_eq_of_isArithFrobAt
-- name    : GroundTheory.Global.arithFrobAt_eq_of_isArithFrobAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:33.221068+00:00
-- url     : https://prove2.me/theorems/d829f8c8-aa0f-5fc4-aa26-d94bd25edaca
-- title:
--   Global: arith Frob At eq of is Arith Frob At
-- statement:
--   The Global construction uses the arith Frob At eq of is Arith Frob At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevFrobenius.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevFrobenius.lean#L16-L26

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

theorem GroundTheory.Global.arithFrobAt_eq_of_isArithFrobAt (w : HeightOneSpectrum (𝓞 L))
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) {τ : Gal(L/F)}
    (hτ : IsArithFrobAt (𝓞 F) τ w.asIdeal) : arithFrobAt (𝓞 F) Gal(L/F) w.asIdeal = τ := by sorry
