-- Prove2me | Theorems.hex_b2.hex_cc.Thm_GlobalTheory_HilbChart_coord_one_tmul_basis
-- name    : GlobalTheory.HilbChart.coord_one_tmul_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:14:32.274132+00:00
-- url     : https://prove2.me/theorems/b2cc4dd3-0229-5eba-8a21-98c91f7d1163
-- title:
--   Hilb Chart: coord one tmul basis
-- statement:
--   The Hilb Chart construction uses the coord one tmul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L35-L37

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

theorem GlobalTheory.HilbChart.coord_one_tmul_basis (c : Fin N → Fin r → S) (m : Fin N) :
    coord e c ((1:S) ⊗ₜ e m) = c m := by sorry
