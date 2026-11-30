-- Prove2me | Theorems.hex_bb.hex_f5.Thm_Formalism_BranchingDeterminantCap_bm_rowcomp_comm_bmEL
-- name    : Formalism.BranchingDeterminantCap.bm_rowcomp_comm_bmEL
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:25:14.856539+00:00
-- url     : https://prove2.me/theorems/bbf543dc-f5a1-4602-ab65-e0e038b57147
-- title:
--   Branching Determinant Cap: bm rowcomp comm bm EL
-- statement:
--   The Branching Determinant Cap construction uses the bm rowcomp comm bm EL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L264-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L264-L267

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

theorem Formalism.BranchingDeterminantCap.bm_rowcomp_comm_bmEL (R : Type*) [CommRing R] (n : ℕ) (ρ : Fin (n + 1) → ℕ) (s t : Fin n) :
    Commute (weightedHomogeneousComponent (rowW (n + 1) n) ρ : Module.End R (BP R n)) (bmEL R n s t) := by sorry
