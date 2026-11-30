-- Prove2me | Theorems.hex_9d.hex_5d.Thm_Formalism_BranchingDeterminantCap_bmG_rowsA
-- name    : Formalism.BranchingDeterminantCap.bmG_rowsA
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:24:10.030675+00:00
-- url     : https://prove2.me/theorems/9d5d56f1-bdd9-4547-a34d-84408ad89945
-- title:
--   Branching Determinant Cap: bm G rows A
-- statement:
--   The Branching Determinant Cap construction uses the bm G rows A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L2231-L2235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L2231-L2235

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap

theorem Formalism.BranchingDeterminantCap.bmG_rowsA {n : ℕ} (i : Fin n) :
    (rowsA i : Fin (i.val + 1) → Fin (n + 1)) =
      fun p => (Fin.castLE (by omega : i.val + 1 ≤ n) p).castSucc := by sorry
