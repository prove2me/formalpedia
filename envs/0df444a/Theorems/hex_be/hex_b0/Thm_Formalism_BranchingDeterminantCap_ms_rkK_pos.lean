-- Prove2me | Theorems.hex_be.hex_b0.Thm_Formalism_BranchingDeterminantCap_ms_rkK_pos
-- name    : Formalism.BranchingDeterminantCap.ms_rkK_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:24:52.598798+00:00
-- url     : https://prove2.me/theorems/beb01c09-2843-4fc1-a330-52bb897e2de5
-- title:
--   Branching Determinant Cap: ms rk K pos
-- statement:
--   The Branching Determinant Cap construction uses the ms rk K pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/MapScale.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/MapScale.lean#L23-L30

import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
open Formalism.HN
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]

theorem Formalism.BranchingDeterminantCap.ms_rkK_pos (b : Basis ι K V) {L : Submodule (𝓞 K) V} (hL : L ≠ ⊥) : 0 < rkK L := by sorry
