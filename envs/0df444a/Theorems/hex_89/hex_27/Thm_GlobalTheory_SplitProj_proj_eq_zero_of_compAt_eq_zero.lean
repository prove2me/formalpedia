-- Prove2me | Theorems.hex_89.hex_27.Thm_GlobalTheory_SplitProj_proj_eq_zero_of_compAt_eq_zero
-- name    : GlobalTheory.SplitProj.proj_eq_zero_of_compAt_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:33:58.747029+00:00
-- url     : https://prove2.me/theorems/89277cb2-12fb-5646-9c33-539ce65342ef
-- title:
--   Split Proj: proj eq zero of comp At eq zero
-- statement:
--   The Split Proj construction uses the proj eq zero of comp At eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceProjectionEqZeroOfPlaceComponentEqZero.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceProjectionEqZeroOfPlaceComponentEqZero.lean#L16-L19

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitProj

theorem GlobalTheory.SplitProj.proj_eq_zero_of_compAt_eq_zero : ∀ (L : Type) [Field L] [NumberField L] (s : ReciprocityTheory.Aut.SplitPlace L)
    (a : ReciprocityTheory.Aut.AL L), ReciprocityTheory.Aut.compAt L s.v a = 0 → s.proj a = 0 := by sorry
