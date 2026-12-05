-- Prove2me | Theorems.hex_c3.hex_d7.Thm_GlobalTheory_T_counit_formalChart_ev_sub_constantCoeff_dvd
-- name    : GlobalTheory.T.counit_formalChart_ev_sub_constantCoeff_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:25:48.529557+00:00
-- url     : https://prove2.me/theorems/c3d75816-ecc2-55b5-ad62-8945c045c992
-- title:
--   T: counit formal Chart ev sub constant Coeff dvd
-- statement:
--   The T construction uses the counit formal Chart ev sub constant Coeff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CounitFormalChartEvSubConstantCoeffDvdStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CounitFormalChartEvSubConstantCoeffDvdStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitFormalChartEvSubConstantCoeffDvd
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitFormalChartEvSubConstantCoeffDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.counit_formalChart_ev_sub_constantCoeff_dvd : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (F : MvPowerSeries (Fin d) O), (p : O) ∣ Coalgebra.counit (R := O) (c.ev n F) - constantCoeff F := by sorry
