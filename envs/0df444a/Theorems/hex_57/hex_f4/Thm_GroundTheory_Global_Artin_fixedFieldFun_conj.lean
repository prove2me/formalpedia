-- Prove2me | Theorems.hex_57.hex_f4.Thm_GroundTheory_Global_Artin_fixedFieldFun_conj
-- name    : GroundTheory.Global.Artin.fixedFieldFun_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:48.525818+00:00
-- url     : https://prove2.me/theorems/57f47051-ed27-5e22-b497-2b916b03c373
-- title:
--   Artin: fixed Field Fun conj
-- statement:
--   The Artin construction uses the fixed Field Fun conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L45-L48

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
omit [IsGalois K L]

theorem GroundTheory.Global.Artin.fixedFieldFun_conj {f : H → ℂ} (hf : IsClassFun f) (g h : Gal(L/fixedField H)) :
    fixedFieldFun H f (h * g * h⁻¹) = fixedFieldFun H f g := by sorry
