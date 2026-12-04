-- Prove2me | Theorems.hex_80.hex_30.Thm_GlobalTheory_PositionRel_sameBlock_of_not
-- name    : GlobalTheory.PositionRel.sameBlock_of_not
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:38:22.582583+00:00
-- url     : https://prove2.me/theorems/8030098b-1624-549e-bca7-7876a8e45daa
-- title:
--   Position Rel: same Block of not
-- statement:
--   The Position Rel construction uses the same Block of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L12-L13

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

theorem GlobalTheory.PositionRel.sameBlock_of_not {a b c : Ix R S} (hab : ¬ sameBlock a b) (hbc : ¬ sameBlock b c) : sameBlock a c := by sorry
