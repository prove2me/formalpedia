-- Prove2me | Theorems.hex_67.hex_3a.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qa_lt_colH
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qa_lt_colH
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:48:06.439749+00:00
-- url     : https://prove2.me/theorems/673ab39b-87b7-4913-910d-c03f87def3e6
-- title:
--   Column Families: qa lt col H
-- statement:
--   The Column Families construction uses the qa lt col H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QaRowStrictMono.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QaRowStrictMono.lean#L26-L28

import Definitions.hex_f0.hex_18.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DefsMod
import Definitions.hex_30.hex_c2.Def_Formalism_GradedWeylDivisibility_StatementD
import Definitions.hex_b3.hex_01.Def_Lemmata_GeneralBFactSecondTer_Imports
import Definitions.hex_e5.hex_a8.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QaRowStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qa_lt_colH {n : ℕ} {mu : Fin n → ℤ} (hmu : Dominant mu) (c : ℤ) (p : Fin n) :
    p.val < colH mu c ↔ c ≤ mu p := by sorry
