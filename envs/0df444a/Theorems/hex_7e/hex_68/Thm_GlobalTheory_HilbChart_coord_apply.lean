-- Prove2me | Theorems.hex_7e.hex_68.Thm_GlobalTheory_HilbChart_coord_apply
-- name    : GlobalTheory.HilbChart.coord_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:09.105286+00:00
-- url     : https://prove2.me/theorems/7e68085c-5ed8-5f79-a187-7a678f6fef71
-- title:
--   Hilb Chart: coord apply
-- statement:
--   The Hilb Chart construction uses the coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L42-L44

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbChart
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
  (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {S : Type} [CommRing S] [Algebra A S]

theorem GlobalTheory.HilbChart.coord_apply (c : Fin N → Fin r → S) (y : S ⊗[A] B) :
    coord e c y = ∑ m, (Algebra.TensorProduct.basis S e).repr y m • c m := by sorry
