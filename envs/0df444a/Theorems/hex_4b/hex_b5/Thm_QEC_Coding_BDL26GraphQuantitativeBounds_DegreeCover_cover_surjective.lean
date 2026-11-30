-- Prove2me | Theorems.hex_4b.hex_b5.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_DegreeCover_cover_surjective
-- name    : QEC.Coding.BDL26GraphQuantitativeBounds.DegreeCover.cover_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:15:52.114818+00:00
-- url     : https://prove2.me/theorems/4bb56773-1582-41f0-8841-5c60e8b4e6ac
-- title:
--   Degree Cover: cover surjective
-- statement:
--   The Degree Cover construction uses the cover surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L466-L490
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L466-L490

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26GraphQuantitativeBounds
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26FiniteAlternatingCore BDL26RXLocalReplacement
open scoped BigOperators Classical
open QEC.Coding.BDL26GraphQuantitativeBounds.DegreeCover
open MultiscaleDecoder
variable {depth : Nat} {V : LevelIndex depth → Type}
variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem QEC.Coding.BDL26GraphQuantitativeBounds.DegreeCover.cover_surjective (G : DecodingGraphFamily depth V) (u : G.Node) :
    Function.Surjective (cover G u) := by sorry
