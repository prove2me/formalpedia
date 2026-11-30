-- Prove2me | Theorems.hex_88.hex_1f.Thm_QEC_Coding_BDL26FiniteCohomology_prefixCocycle_value
-- name    : QEC.Coding.BDL26FiniteCohomology.prefixCocycle_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:26:37.003515+00:00
-- url     : https://prove2.me/theorems/881f98f3-0258-42cf-88c3-249fbf5c157c
-- title:
--   BDL26 Finite Cohomology: prefix Cocycle value
-- statement:
--   The BDL26 Finite Cohomology construction uses the prefix Cocycle value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/FiniteCohomology.lean#L97-L98
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/FiniteCohomology.lean#L97-L98

import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_d8.hex_a0.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26FiniteCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open BDL26IndexedDecoder MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26FiniteCohomology.prefixCocycle_value (S : OddScale) (n : Nat) (w : Cocycle S 0) :
    (prefixCocycle S n w).1 = BDL26AlternatingCochain.map1 S n w.1 := by sorry

attribute [defeq] QEC.Coding.BDL26FiniteCohomology.prefixCocycle_value
