-- Prove2me | Theorems.hex_db.hex_4e.Thm_P2M_GlobalTheory_PositionRel_sameBlock_symm__e2acd6b4a8f2
-- name    : P2M_GlobalTheory_PositionRel_sameBlock_symm__e2acd6b4a8f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:59.979258+00:00
-- url     : https://prove2.me/theorems/db4eff82-2a0e-5b1f-9869-fed92cb1867f
-- title:
--   P2 M Global Theory Position Rel same Block symm  e2acd6b4a8f2: P2 M Global Theory Position Rel same Block symm  e2acd6b4a8f2
-- statement:
--   The P2 M Global Theory Position Rel same Block symm  e2acd6b4a8f2 construction uses the P2 M Global Theory Position Rel same Block symm  e2acd6b4a8f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L15-L16

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem P2M_GlobalTheory_PositionRel_sameBlock_symm__e2acd6b4a8f2 {a b : Ix R S} (h : sameBlock a b) : sameBlock b a := by sorry

alias «GlobalTheory».«PositionRel».«sameBlock_symm'» := P2M_GlobalTheory_PositionRel_sameBlock_symm__e2acd6b4a8f2
