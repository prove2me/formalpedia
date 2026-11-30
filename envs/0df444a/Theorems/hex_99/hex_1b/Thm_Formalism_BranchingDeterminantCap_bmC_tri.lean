-- Prove2me | Theorems.hex_99.hex_1b.Thm_Formalism_BranchingDeterminantCap_bmC_tri
-- name    : Formalism.BranchingDeterminantCap.bmC_tri
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:20:31.591177+00:00
-- url     : https://prove2.me/theorems/991bfaba-d49b-41e8-b1c7-8b737136b287
-- title:
--   Branching Determinant Cap: bm C tri
-- statement:
--   The Branching Determinant Cap construction uses the bm C tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L989-L1004
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L989-L1004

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

theorem Formalism.BranchingDeterminantCap.bmC_tri {r n : ℕ} (m : Fin r × Fin n →₀ ℕ) (hm : Interlaced m) (hr : n ≤ r) :
    ∀ (k : ℕ) (j : Fin n), j.val = k → ∀ a : Fin r, a.val < k → m (a, j) = 0 := by sorry
