-- Prove2me | Theorems.hex_bb.hex_ff.Thm_ColomboGeneralK2_pfTailIndex_ne_one
-- name    : ColomboGeneralK2.pfTailIndex_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:46.17904+00:00
-- url     : https://prove2.me/theorems/bbfffce3-75c6-4632-8374-f79e673d862b
-- title:
--   Colombo General K2: pf Tail Index ne one
-- statement:
--   The Colombo General K2 construction uses the pf Tail Index ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean#L276-L281
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean#L276-L281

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

theorem ColomboGeneralK2.pfTailIndex_ne_one {n : Nat} (i : Fin (2 * n)) :
    pfTailIndex n i ≠ 1 := by sorry
