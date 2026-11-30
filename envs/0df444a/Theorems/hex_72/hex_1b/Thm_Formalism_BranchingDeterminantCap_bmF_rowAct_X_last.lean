-- Prove2me | Theorems.hex_72.hex_1b.Thm_Formalism_BranchingDeterminantCap_bmF_rowAct_X_last
-- name    : Formalism.BranchingDeterminantCap.bmF_rowAct_X_last
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:23:09.84853+00:00
-- url     : https://prove2.me/theorems/721b47b5-eacb-4084-aaeb-13ac95aa5ace
-- title:
--   Branching Determinant Cap: bm F row Act X last
-- statement:
--   The Branching Determinant Cap construction uses the bm F row Act X last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L1897-L1900
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L1897-L1900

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

theorem Formalism.BranchingDeterminantCap.bmF_rowAct_X_last (R : Type*) [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (s : Fin n) :
    rowAct R (extM R g) (X (Fin.last n, s) : BP R n) = X (Fin.last n, s) := by sorry
