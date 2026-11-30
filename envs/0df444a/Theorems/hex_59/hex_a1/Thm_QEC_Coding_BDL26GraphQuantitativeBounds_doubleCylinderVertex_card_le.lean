-- Prove2me | Theorems.hex_59.hex_a1.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_doubleCylinderVertex_card_le
-- name    : QEC.Coding.BDL26GraphQuantitativeBounds.doubleCylinderVertex_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T01:35:06.188101+00:00
-- url     : https://prove2.me/theorems/59a1f220-70c8-42a2-bc5c-1bfc954255b8
-- title:
--   BDL26 Graph Quantitative Bounds: double Cylinder Vertex card le
-- statement:
--   Intrinsic local zero-cells fit the explicit quadratic envelope.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L252-L262
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/GraphQuantitativeBounds.lean#L252-L262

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

theorem QEC.Coding.BDL26GraphQuantitativeBounds.doubleCylinderVertex_card_le (P : TannerSquarePresentation)
    (A : TannerSquareAdmissible P) (h : BoundedValence P) (x : P.X) (S : OddScale) :
    Fintype.card (DoubleCylinderVertex P x S) ≤ localCoordinateBound S := by sorry
