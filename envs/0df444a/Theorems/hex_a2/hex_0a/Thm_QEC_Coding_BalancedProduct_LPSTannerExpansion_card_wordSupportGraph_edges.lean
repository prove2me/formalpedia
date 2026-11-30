-- Prove2me | Theorems.hex_a2.hex_0a.Thm_QEC_Coding_BalancedProduct_LPSTannerExpansion_card_wordSupportGraph_edges
-- name    : QEC.Coding.BalancedProduct.LPSTannerExpansion.card_wordSupportGraph_edges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T07:29:23.38111+00:00
-- url     : https://prove2.me/theorems/a20a912d-496e-4492-9f53-7575938c10d5
-- title:
--   LPSTanner Expansion: card word Support Graph edges
-- statement:
--   The LPSTanner Expansion construction uses the card word Support Graph edges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/LPSTannerExpansion.lean#L94-L100
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/LPSTannerExpansion.lean#L94-L100

import Definitions.hex_7e.hex_fa.Def_QEC_Coding_BalancedProduct_LPSTanner
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Definitions.hex_0a.hex_24.Def_QEC_Coding_BalancedProduct_LPSTannerExpansion
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LPSTannerExpansion
open Classical
open QEC.Coding
open QEC.Coding.BalancedProduct
open LPSTanner LPSGraph GVPlus

theorem QEC.Coding.BalancedProduct.LPSTannerExpansion.card_wordSupportGraph_edges
    (q : ℕ) [Fact q.Prime]
    (hq : legendreSym q 401 = -1)
    (x : Word (ZMod 2) (Edge401 q hq)) :
    Fintype.card (wordSupportGraph q hq x).edgeSet = HammingWeight x := by sorry
