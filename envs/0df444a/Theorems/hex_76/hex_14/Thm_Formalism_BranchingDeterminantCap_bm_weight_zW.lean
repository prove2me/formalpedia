-- Prove2me | Theorems.hex_76.hex_14.Thm_Formalism_BranchingDeterminantCap_bm_weight_zW
-- name    : Formalism.BranchingDeterminantCap.bm_weight_zW
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:04:27.298964+00:00
-- url     : https://prove2.me/theorems/7614f4c3-4d86-4bc7-b911-e2d27e970dc2
-- title:
--   Branching Determinant Cap: bm weight z W
-- statement:
--   The Branching Determinant Cap construction uses the bm weight z W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L179-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L179-L183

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

theorem Formalism.BranchingDeterminantCap.bm_weight_zW {n : ℕ} (m : Fin (n + 1) × Fin n →₀ ℕ) (s : Fin n) :
    Finsupp.weight (zW n) m s = (m (Fin.last n, s) : ℤ) := by sorry
