-- Prove2me | Theorems.hex_c4.hex_d5.Thm_GroundTheory_Global_IdeleGroup_smulQuotient_mul_apply
-- name    : GroundTheory.Global.IdeleGroup.smulQuotient_mul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:48.394365+00:00
-- url     : https://prove2.me/theorems/c4d5c03d-3753-5a1d-812e-ddba05aa4196
-- title:
--   Idele Group: smul Quotient mul apply
-- statement:
--   The Idele Group construction uses the smul Quotient mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/IdeleActionQuotient.lean#L209-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/IdeleActionQuotient.lean#L209-L231

import Mathlib
import Definitions.hex_6a.hex_c4.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleAction
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_32.hex_26.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleActionQuotient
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

theorem GroundTheory.Global.IdeleGroup.smulQuotient_mul_apply (s t : IdeleGroup K) (I : 𝓘)
    (q : K ⧸ ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
    smulQuotient (s * t) I q =
      Submodule.quotEquivOfEq _ _ (by rw [mul_smul]) (smulQuotient s (t • I) (smulQuotient t I q)) := by sorry
