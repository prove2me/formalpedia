-- Prove2me | Theorems.hex_79.hex_09.Thm_Formalism_BranchingDeterminantCap_elemDeriv_embed_comm
-- name    : Formalism.BranchingDeterminantCap.elemDeriv_embed_comm
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:26:34.448807+00:00
-- url     : https://prove2.me/theorems/79096494-63d3-4198-9d0c-db68556c8651
-- title:
--   Branching Determinant Cap: elem Deriv embed comm
-- statement:
--   The Branching Determinant Cap construction uses the elem Deriv embed comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L488-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L488-L497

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

theorem Formalism.BranchingDeterminantCap.elemDeriv_embed_comm (R : Type*) [CommRing R] (n : ℕ) (s t : Fin n) (f : MvPolynomial (Fin n × Fin n) R) :
    bmE R n s t (emb R n f) = emb R n (ndE R n n s t f) := by sorry
