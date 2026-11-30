-- Prove2me | Theorems.hex_89.hex_7c.Thm_GroundTheory_PAdicHodge_ringHom_ext_of_residue
-- name    : GroundTheory.PAdicHodge.ringHom_ext_of_residue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:25.601997+00:00
-- url     : https://prove2.me/theorems/897caad6-9cc6-426a-be8e-b37583a57582
-- title:
--   PAdic Hodge: ring Hom ext of residue
-- statement:
--   The PAdic Hodge construction uses the ring Hom ext of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L369-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L369-L405

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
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
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]

theorem GroundTheory.PAdicHodge.ringHom_ext_of_residue (f g : WittVector p (ResidueField (normInteger K)) →+* normInteger K)
    (h : ∀ w, residue (normInteger K) (f w) = residue (normInteger K) (g w)) : f = g := by sorry
