-- Prove2me | Theorems.hex_76.hex_b4.Thm_GlobalTheory_BinomRight_prod_eq_sum
-- name    : GlobalTheory.BinomRight.prod_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:54.461476+00:00
-- url     : https://prove2.me/theorems/76b49553-262a-5452-a54c-9d976ff67bb9
-- title:
--   Binom Right: prod eq sum
-- statement:
--   The Binom Right construction uses the prod eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L59-L68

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

theorem GlobalTheory.BinomRight.prod_eq_sum (α : Fin d ⊕ Fin d →₀ ℕ) :
    (α.prod fun s k => (Sum.elim x1 (fun i => (x2 i + x3 i : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R)) s) ^ k) =
      ∑ J ∈ Fintype.piFinset (fun i => Finset.range (α (Sum.inr i) + 1)),
        monomial (expo α J) (∏ i, ((α (Sum.inr i)).choose (J i) : R)) := by sorry
