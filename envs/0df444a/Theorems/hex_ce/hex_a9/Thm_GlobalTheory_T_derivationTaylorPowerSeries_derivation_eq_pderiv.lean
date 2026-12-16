-- Prove2me | Theorems.hex_ce.hex_a9.Thm_GlobalTheory_T_derivationTaylorPowerSeries_derivation_eq_pderiv
-- name    : GlobalTheory.T.derivationTaylorPowerSeries_derivation_eq_pderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:25.879943+00:00
-- url     : https://prove2.me/theorems/cea9b149-93fb-5267-8393-606f06fb14b9
-- title:
--   T: derivation Taylor Power Series derivation eq pderiv
-- statement:
--   The T construction uses the derivation Taylor Power Series derivation eq pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesDerivationEqPderivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesDerivationEqPderivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesDerivationEqPderiv
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesDerivationEqPderivStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivationTaylorPowerSeries_derivation_eq_pderiv : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ B] (n : ℕ) (ev : A →+* B) (ds : Fin n → Derivation ℤ A A), (∀ a b f, ds a (ds b f) = ds b (ds a f)) → ∀ a f, taylor ev (fun i => ⇑(ds i)) (ds a f) = MvPowerSeries.pderiv B a (taylor ev (fun i => ⇑(ds i)) f) := by sorry
