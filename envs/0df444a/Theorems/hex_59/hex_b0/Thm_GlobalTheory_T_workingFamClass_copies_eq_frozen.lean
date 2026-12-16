-- Prove2me | Theorems.hex_59.hex_b0.Thm_GlobalTheory_T_workingFamClass_copies_eq_frozen
-- name    : GlobalTheory.T.workingFamClass_copies_eq_frozen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:45:25.29947+00:00
-- url     : https://prove2.me/theorems/59b07351-de39-532d-8f0a-5f564fabe80b
-- title:
--   T: working Fam Class copies eq frozen
-- statement:
--   The T construction uses the working Fam Class copies eq frozen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WorkingFamClassCopiesEqFrozenStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WorkingFamClassCopiesEqFrozenStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fd.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingFamClassCopiesEqFrozen
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_a5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingFamClassCopiesEqFrozenStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.workingFamClass_copies_eq_frozen : (∀ (𝒜 : FamClass) (eps : ℝ) (Fm : FamP eps), (GlobalTheory.Cp.D3 3 𝒜 Fm ↔ W3 𝒜 Fm) ∧ (Formalism.MainNotions.WithTw (Formalism.MainNotions.WithSm (GlobalTheory.Cp.WithChN 𝒜)) Fm ↔ W1 𝒜 Fm)) ∧ ∀ (eps : ℝ) (Fm : FamP eps), DQ.Duty7 Fm → GlobalTheory.Cp.Duty Fm := by sorry
