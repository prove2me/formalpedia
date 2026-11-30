-- Prove2me | Theorems.hex_56.hex_06.Thm_ColomboGeneralK2_pfRowTransform_coordinatePair_apply
-- name    : ColomboGeneralK2.pfRowTransform_coordinatePair_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:27.725303+00:00
-- url     : https://prove2.me/theorems/5606e54d-66fe-52b7-9592-005c95286c69
-- title:
--   Colombo General K2: pf Row Transform coordinate Pair apply
-- statement:
--   The Colombo General K2 construction uses the pf Row Transform coordinate Pair apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean#L126-L132
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean#L126-L132

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000

theorem ColomboGeneralK2.pfRowTransform_coordinatePair_apply {n : Nat}
    (P : Matrix (Fin n) (Fin n) Real) (t : Fin (n * n))
    (i : Fin n) (side : Fin 2) :
    pfRowTransform P (coordinatePair n) t i side =
      let q := (finProdFinEquiv (m := n) (n := n)).symm t
      if side = 0 then P i q.1 else P i q.2 := by sorry
