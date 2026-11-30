-- Prove2me | Theorems.hex_d3.hex_d3.Thm_GlobalTheory_SkewCount_card_ker_linear
-- name    : GlobalTheory.SkewCount.card_ker_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:51.656485+00:00
-- url     : https://prove2.me/theorems/d3d33152-6ace-5616-9d06-fdc1185bc1f7
-- title:
--   Skew Count: card ker linear
-- statement:
--   The Skew Count construction uses the card ker linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L8-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L8-L41

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SkewCount

theorem GlobalTheory.SkewCount.card_ker_linear {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (γ : ι → K) (p : ι) (hp : IsUnit (γ p)) :
    Nat.card {a : ι → K // ∑ i, a i * γ i = 0} = Nat.card K ^ (Fintype.card ι - 1) := by sorry
