-- Prove2me | Theorems.hex_b6.hex_bf.Thm_GlobalTheory_FlagCurve_card_filter_fin_le_val
-- name    : GlobalTheory.FlagCurve.card_filter_fin_le_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:47.827672+00:00
-- url     : https://prove2.me/theorems/b6bf2808-86b4-5703-9ac0-0a31f2145535
-- title:
--   Flag Curve: card filter fin le val
-- statement:
--   The Flag Curve construction uses the card filter fin le val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardCrossingSetEqGrassmannianDim.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardCrossingSetEqGrassmannianDim.lean#L20-L30

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_38.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve

theorem GlobalTheory.FlagCurve.card_filter_fin_le_val (N j : ℕ) :
    (Finset.univ.filter fun b : Fin N => j ≤ (b : ℕ)).card = N - j := by sorry
