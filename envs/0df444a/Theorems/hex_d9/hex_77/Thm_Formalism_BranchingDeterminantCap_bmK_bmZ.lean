-- Prove2me | Theorems.hex_d9.hex_77.Thm_Formalism_BranchingDeterminantCap_bmK_bmZ
-- name    : Formalism.BranchingDeterminantCap.bmK_bmZ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:24:45.14182+00:00
-- url     : https://prove2.me/theorems/d9771b21-9428-4660-b59e-647bbf70076b
-- title:
--   Branching Determinant Cap: bm K bm Z
-- statement:
--   The Branching Determinant Cap construction uses the bm K bm Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L2411-L2413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L2411-L2413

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

theorem Formalism.BranchingDeterminantCap.bmK_bmZ (R : Type*) [CommRing R] (n : ℕ) (k l : Fin n) (u : ℤ) (G : BP R n) :
    bmZ R n k l (bmCap R n u G) = bmCap R n u (bmZ R n k l G) := by sorry
