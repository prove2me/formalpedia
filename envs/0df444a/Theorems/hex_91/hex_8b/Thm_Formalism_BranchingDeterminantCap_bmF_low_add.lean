-- Prove2me | Theorems.hex_91.hex_8b.Thm_Formalism_BranchingDeterminantCap_bmF_low_add
-- name    : Formalism.BranchingDeterminantCap.bmF_low_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:02:37.588862+00:00
-- url     : https://prove2.me/theorems/918b7db7-787a-4269-9287-96e72c0014c3
-- title:
--   Branching Determinant Cap: bm F low add
-- statement:
--   The Branching Determinant Cap construction uses the bm F low add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L1612-L1617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L1612-L1617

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

theorem Formalism.BranchingDeterminantCap.bmF_low_add {R : Type*} [CommRing R] {n : ℕ} {D : ℤ} {L L' : BP R n} (h : IsLow D L)
    (h' : IsLow D L') : IsLow D (L + L') := by sorry
