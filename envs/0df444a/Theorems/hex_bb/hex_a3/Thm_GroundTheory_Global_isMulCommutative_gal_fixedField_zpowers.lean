-- Prove2me | Theorems.hex_bb.hex_a3.Thm_GroundTheory_Global_isMulCommutative_gal_fixedField_zpowers
-- name    : GroundTheory.Global.isMulCommutative_gal_fixedField_zpowers
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:18.189677+00:00
-- url     : https://prove2.me/theorems/bba3a73e-6f40-529c-9be1-3f9ff4569623
-- title:
--   Global: is Mul Commutative gal fixed Field zpowers
-- statement:
--   The Global construction uses the is Mul Commutative gal fixed Field zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L46-L54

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

theorem GroundTheory.Global.isMulCommutative_gal_fixedField_zpowers (σ : Gal(L/K)) :
    IsMulCommutative Gal(L/fixedField (Subgroup.zpowers σ)) := by sorry
