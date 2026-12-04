-- Prove2me | Theorems.hex_51.hex_f0.Thm_GlobalTheory_AugNil_aug_nil
-- name    : GlobalTheory.AugNil.aug_nil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:55:00.488697+00:00
-- url     : https://prove2.me/theorems/51f04782-9e2a-587c-b5f7-11e62f501c6f
-- title:
--   Aug Nil: aug nil
-- statement:
--   The Aug Nil construction uses the aug nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupChartLevelOneNilpotentModP.lean#L39-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupChartLevelOneNilpotentModP.lean#L39-L73

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_62.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupChartLevelOneNilpotentModP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.AugNil

theorem GlobalTheory.AugNil.aug_nil : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ)
    (c : QLog.Chart G d), ∃ N : ℕ, ∀ f : MvPowerSeries (Fin d) O, constantCoeff f = 0 →
      (p : G.A 1) ∣ c.ev 1 f ^ N := by sorry
