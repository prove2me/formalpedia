-- Prove2me | Theorems.hex_74.hex_d6.Thm_GlobalTheory_GLq_ResCuspProd_sort_insert_map_succ
-- name    : GlobalTheory.GLq.ResCuspProd.sort_insert_map_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:03.476161+00:00
-- url     : https://prove2.me/theorems/74d6828e-05fa-545c-87a1-2309627379b5
-- title:
--   Res Cusp Prod: sort insert map succ
-- statement:
--   The Res Cusp Prod construction uses the sort insert map succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L164-L169

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.ResCuspProd.sort_insert_map_succ (p : Pc g) (L : List (Pc g)) (J : Finset (Fin L.length)) :
    ((insert 0 (J.map (Fin.succEmb L.length)) : Finset (Fin (p :: L).length)).sort (· ≤ ·)).map (p :: L).get =
      p :: (J.sort (· ≤ ·)).map L.get := by sorry
