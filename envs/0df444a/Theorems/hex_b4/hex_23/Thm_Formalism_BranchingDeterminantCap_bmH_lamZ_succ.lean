-- Prove2me | Theorems.hex_b4.hex_23.Thm_Formalism_BranchingDeterminantCap_bmH_lamZ_succ
-- name    : Formalism.BranchingDeterminantCap.bmH_lamZ_succ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:33:26.161163+00:00
-- url     : https://prove2.me/theorems/b423ea57-8daa-471a-9fac-fd3dc12fe444
-- title:
--   Branching Determinant Cap: bm H lam Z succ
-- statement:
--   The Branching Determinant Cap construction uses the bm H lam Z succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L1263-L1265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L1263-L1265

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

theorem Formalism.BranchingDeterminantCap.bmH_lamZ_succ {n : ℕ} (lam : Fin n → ℕ) (i : Fin n) :
    lamZ lam i.succ = (nuNext lam i : ℤ) := by sorry
