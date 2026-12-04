-- Prove2me | Theorems.hex_6f.hex_60.Thm_GlobalTheory_BinomRight_expo_inr_inr
-- name    : GlobalTheory.BinomRight.expo_inr_inr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:27.814376+00:00
-- url     : https://prove2.me/theorems/6f6085b9-b66f-50e7-9294-ff9dca947c41
-- title:
--   Binom Right: expo inr inr
-- statement:
--   The Binom Right construction uses the expo inr inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L52-L57

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.BinomRight
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.BinomRight.expo_inr_inr (α : Fin d ⊕ Fin d →₀ ℕ) (J : Fin d → ℕ) (i : Fin d) :
    expo α J (Sum.inr (Sum.inr i)) = α (Sum.inr i) - J i := by sorry
