-- Prove2me | Theorems.hex_b5.hex_ab.Thm_P2M_GlobalTheory_PositionRel_sameBlock_trans__52fe5c154d38
-- name    : P2M_GlobalTheory_PositionRel_sameBlock_trans__52fe5c154d38
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:38.356861+00:00
-- url     : https://prove2.me/theorems/b5ab0096-b3e2-576d-beba-70ef058bc866
-- title:
--   P2 M Global Theory Position Rel same Block trans  52fe5c154d38: P2 M Global Theory Position Rel same Block trans  52fe5c154d38
-- statement:
--   The P2 M Global Theory Position Rel same Block trans  52fe5c154d38 construction uses the P2 M Global Theory Position Rel same Block trans  52fe5c154d38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L18-L19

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

theorem P2M_GlobalTheory_PositionRel_sameBlock_trans__52fe5c154d38 {a b c : Ix R S} (hab : sameBlock a b) (hbc : sameBlock b c) : sameBlock a c := by sorry

alias «GlobalTheory».«PositionRel».«sameBlock_trans'» := P2M_GlobalTheory_PositionRel_sameBlock_trans__52fe5c154d38
