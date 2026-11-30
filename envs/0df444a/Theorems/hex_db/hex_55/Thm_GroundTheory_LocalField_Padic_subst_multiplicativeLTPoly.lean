-- Prove2me | Theorems.hex_db.hex_55.Thm_GroundTheory_LocalField_Padic_subst_multiplicativeLTPoly
-- name    : GroundTheory.LocalField.Padic.subst_multiplicativeLTPoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:14:12.32383+00:00
-- url     : https://prove2.me/theorems/db5565b9-7e89-540b-9a75-e0569928ecd8
-- title:
--   Padic: subst multiplicative LTPoly
-- statement:
--   The Padic construction uses the subst multiplicative LTPoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L79-L85

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime]

theorem GroundTheory.LocalField.Padic.subst_multiplicativeLTPoly {τ : Type*} {a : MvPowerSeries τ 𝒪[ℚ_[p]]}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    PowerSeries.subst a (multiplicativeLTPoly p : PowerSeries 𝒪[ℚ_[p]]) = (1 + a) ^ p - 1 := by sorry
