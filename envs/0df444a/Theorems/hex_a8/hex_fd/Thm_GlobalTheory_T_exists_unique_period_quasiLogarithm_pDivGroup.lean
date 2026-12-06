-- Prove2me | Theorems.hex_a8.hex_fd.Thm_GlobalTheory_T_exists_unique_period_quasiLogarithm_pDivGroup
-- name    : GlobalTheory.T.exists_unique_period_quasiLogarithm_pDivGroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:29:40.22796+00:00
-- url     : https://prove2.me/theorems/a8fd3c57-ac48-5e3f-81ee-59a6bfb1eadf
-- title:
--   T: exists unique period quasi Logarithm p Div Group
-- statement:
--   The T construction uses the exists unique period quasi Logarithm p Div Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePeriodQuasiLogarithmPDivGroupStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePeriodQuasiLogarithmPDivGroupStatement.lean#L6-L7

import Mathlib
import Definitions.hex_85.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePeriodQuasiLogarithmPDivGroup
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePeriodQuasiLogarithmPDivGroupStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unique_period_quasiLogarithm_pDivGroup : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (f : MvPowerSeries (Fin d) F.Q) (t : G.Tate), QL μ' ⊤ f → ∃! y : F.B, c.HasPeriod F.θ t f y := by sorry
