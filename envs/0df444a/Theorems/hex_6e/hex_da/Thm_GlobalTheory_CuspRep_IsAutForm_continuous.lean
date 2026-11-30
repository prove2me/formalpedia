-- Prove2me | Theorems.hex_6e.hex_da.Thm_GlobalTheory_CuspRep_IsAutForm_continuous
-- name    : GlobalTheory.CuspRep.IsAutForm.continuous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:08:29.043044+00:00
-- url     : https://prove2.me/theorems/6eda50b5-076d-52d7-be5b-a3a862e32af5
-- title:
--   Is Aut Form: continuous
-- statement:
--   The Is Aut Form construction uses the continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLContinuous.lean#L29-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLContinuous.lean#L29-L46

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Topology
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.IsAutForm.continuous {φ : Sm E a} (h : IsAutForm φ) : Continuous φ.1 := by sorry
