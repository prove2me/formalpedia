-- Prove2me | Theorems.hex_91.hex_3b.Thm_ColomboGeneralK2_Odd_volterraColumnKernel_integrable
-- name    : ColomboGeneralK2.Odd.volterraColumnKernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:22.401147+00:00
-- url     : https://prove2.me/theorems/913b46c4-0142-56f8-87de-0c2570b947c8
-- title:
--   Odd: volterra Column Kernel integrable
-- statement:
--   The Odd construction uses the volterra Column Kernel integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L367-L373
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L367-L373

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.volterraColumnKernel_integrable {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    ∀ row col, Integrable (volterraColumnKernel q x s u row col) := by sorry
