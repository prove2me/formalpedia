-- Prove2me | Theorems.hex_68.hex_73.Thm_GlobalTheory_BinomRight_sumElim_eq_expo_iff
-- name    : GlobalTheory.BinomRight.sumElim_eq_expo_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:39.444564+00:00
-- url     : https://prove2.me/theorems/687399c8-a200-51f4-bd2f-1f479f43a23d
-- title:
--   Binom Right: sum Elim eq expo iff
-- statement:
--   The Binom Right construction uses the sum Elim eq expo iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L76-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L76-L99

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

theorem GlobalTheory.BinomRight.sumElim_eq_expo_iff (α : Fin d ⊕ Fin d →₀ ℕ) (a b e : Fin d →₀ ℕ) (J : Fin d → ℕ)
    (hJ : ∀ i, J i ≤ α (Sum.inr i)) :
    Finsupp.sumElim a (Finsupp.sumElim b e) = expo α J ↔
      α = Finsupp.sumElim a (b + e) ∧ J = ⇑b := by sorry
