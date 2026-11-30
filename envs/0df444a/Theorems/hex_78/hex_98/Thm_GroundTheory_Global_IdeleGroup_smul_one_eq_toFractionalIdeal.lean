-- Prove2me | Theorems.hex_78.hex_98.Thm_GroundTheory_Global_IdeleGroup_smul_one_eq_toFractionalIdeal
-- name    : GroundTheory.Global.IdeleGroup.smul_one_eq_toFractionalIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:12:32.496255+00:00
-- url     : https://prove2.me/theorems/7898359b-75ae-4947-8506-38836aebff27
-- title:
--   Idele Group: smul one eq to Fractional Ideal
-- statement:
--   The Idele Group construction uses the smul one eq to Fractional Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/IdeleAction.lean#L171-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/IdeleAction.lean#L171-L172

import Mathlib
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_6a.hex_c4.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleAction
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
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero FractionalIdeal
open scoped NumberField.AdeleRing nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.IdeleGroup
local notation "𝓘" => (FractionalIdeal (𝓞 K)⁰ K)ˣ

theorem GroundTheory.Global.IdeleGroup.smul_one_eq_toFractionalIdeal (s : IdeleGroup K) : s • (1 : 𝓘) = toFractionalIdeal s := by sorry
