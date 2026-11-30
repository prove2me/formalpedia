-- Prove2me | Theorems.hex_bc.hex_64.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_relIndex_ne_zero_and_le_of_nsmul_mem_24a8c0a6e74d
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_relIndex_ne_zero_and_le_of_nsmul_mem_24a8c0a6e74d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:19.995552+00:00
-- url     : https://prove2.me/theorems/bc64566f-b15a-5e12-beda-6370e85e20a9
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume rel Index ne zero and le of nsmul mem 24a8c0a6e74d: P2 M Ground Theory Heights  Heights Finite Covolume rel Index ne zero and le of nsmul mem 24a8c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume rel Index ne zero and le of nsmul mem 24a8c0a6e74d construction uses the P2 M Ground Theory Heights  Heights Finite Covolume rel Index ne zero and le of nsmul mem 24a8c0a6e74d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L16-L34

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_relIndex_ne_zero_and_le_of_nsmul_mem_24a8c0a6e74d {W : Type*} [AddCommGroup W]
    [Module.IsTorsionFree ℤ W] {L P : AddSubgroup W} {Q : Submodule ℤ W} [Module.Finite ℤ Q]
    (hLP : L ≤ P) (hPQ : P.toIntSubmodule ≤ Q) {n : ℕ} (hn : n ≠ 0) (hnL : ∀ y ∈ P, n • y ∈ L) :
    L.relIndex P ≠ 0 ∧ L.relIndex P ≤ n ^ finrank ℤ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«relIndex_ne_zero_and_le_of_nsmul_mem» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_relIndex_ne_zero_and_le_of_nsmul_mem_24a8c0a6e74d
