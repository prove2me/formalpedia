-- Prove2me | Theorems.hex_b7.hex_12.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_rankThree_triangle_face_incidence_formula
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.rankThree_triangle_face_incidence_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T18:36:18.184302+00:00
-- url     : https://prove2.me/theorems/b712a4da-0fb9-444f-9ccb-b7a613c956d0
-- title:
--   Cartwright Steger: rank Three triangle face incidence formula
-- statement:
--   Exact rank-three top-face formula, derived from the actual finite
--   Cartwright--Steger Cayley complex.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/QuotientComplex.lean#L1481-L1492
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/QuotientComplex.lean#L1481-L1492

import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_98.hex_c1.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_ApartmentCompletion
import Definitions.hex_30.hex_11.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingQuotient
import Definitions.hex_97.hex_e2.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_CayleyClique
import Definitions.hex_a4.hex_bb.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_SimplicialChain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Definitions.hex_f6.hex_5c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_QuotientComplex
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Finset

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.rankThree_triangle_face_incidence_formula
    (P : BasePrime) (level : Nat) :
    3 * Fintype.card
        (SimplicialChain.Face (lsvTwoDimensionalQuotient P level) 3) =
      Fintype.card (IndexFiniteGroup P .three level) *
        Fintype.card
          {σ : SimplicialChain.Face
              (lsvTwoDimensionalQuotient P level) 3 //
            1 ∈ σ.vertices} := by sorry
