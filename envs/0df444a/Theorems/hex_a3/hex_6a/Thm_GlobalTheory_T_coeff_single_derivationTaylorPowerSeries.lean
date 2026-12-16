-- Prove2me | Theorems.hex_a3.hex_6a.Thm_GlobalTheory_T_coeff_single_derivationTaylorPowerSeries
-- name    : GlobalTheory.T.coeff_single_derivationTaylorPowerSeries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:39:38.796616+00:00
-- url     : https://prove2.me/theorems/a36a79f1-fc4b-5a17-846e-8c50f351df70
-- title:
--   T: coeff single derivation Taylor Power Series
-- statement:
--   The T construction uses the coeff single derivation Taylor Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSingleDerivationTaylorPowerSeriesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSingleDerivationTaylorPowerSeriesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_97.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSingleDerivationTaylorPowerSeries
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSingleDerivationTaylorPowerSeriesStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_single_derivationTaylorPowerSeries : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ B] (n : ℕ) (ev : A →+* B) (ds : Fin n → Derivation ℤ A A) (j : Fin n) (f : A), MvPowerSeries.coeff (Finsupp.single j 1) (taylor ev (fun i => ⇑(ds i)) f) = ev (ds j f) := by sorry
