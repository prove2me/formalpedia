-- Prove2me | Theorems.hex_ab.hex_5f.Thm_GlobalTheory_BinomLeft_coeff_prod_pow_add
-- name    : GlobalTheory.BinomLeft.coeff_prod_pow_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:23.889677+00:00
-- url     : https://prove2.me/theorems/ab5fdcfd-cc3c-52d8-9bf1-8f0404f6006e
-- title:
--   Binom Left: coeff prod pow add
-- statement:
--   The Binom Left construction uses the coeff prod pow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowFirstAddSecondThreeGroups.lean#L58-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowFirstAddSecondThreeGroups.lean#L58-L86

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.BinomLeft
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.BinomLeft.coeff_prod_pow_add (α : Fin d ⊕ Fin d →₀ ℕ) (a b e : Fin d →₀ ℕ) :
    coeff (Finsupp.sumElim a (Finsupp.sumElim b e))
        (α.prod fun s k => (Sum.elim (fun i => (x1 i + x2 i : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R)) x3 s) ^ k) =
      if α = Finsupp.sumElim (a + b) e then (∏ i, ((a + b) i).choose (a i) : R) else 0 := by sorry
