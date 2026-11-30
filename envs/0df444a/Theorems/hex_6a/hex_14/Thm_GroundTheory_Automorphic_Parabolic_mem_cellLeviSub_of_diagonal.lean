-- Prove2me | Theorems.hex_6a.hex_14.Thm_GroundTheory_Automorphic_Parabolic_mem_cellLeviSub_of_diagonal
-- name    : GroundTheory.Automorphic.Parabolic.mem_cellLeviSub_of_diagonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:07.324931+00:00
-- url     : https://prove2.me/theorems/6a1451b4-1407-58e8-b4da-3cfd0cc8c1c6
-- title:
--   Parabolic: mem cell Levi Sub of diagonal
-- statement:
--   The Parabolic construction uses the mem cell Levi Sub of diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L70-L76

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.mem_cellLeviSub_of_diagonal (x : levi F n δ) (d : Fin n → F)
    (hx : ((x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = diagonal d) :
    x ∈ cellLeviSub F β δ w := by sorry
