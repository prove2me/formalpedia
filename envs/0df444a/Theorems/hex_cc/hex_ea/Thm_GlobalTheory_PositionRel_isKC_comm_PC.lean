-- Prove2me | Theorems.hex_cc.hex_ea.Thm_GlobalTheory_PositionRel_isKC_comm_PC
-- name    : GlobalTheory.PositionRel.isKC_comm_PC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:39:05.054949+00:00
-- url     : https://prove2.me/theorems/ccea268d-dc5c-5e36-aade-a9c93d253ae1
-- title:
--   Position Rel: is KC comm PC
-- statement:
--   The Position Rel construction uses the is KC comm PC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L29-L38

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

theorem GlobalTheory.PositionRel.isKC_comm_PC {X Y : Mat R S} (hX : IsPC X) (hY : IsPC Y) : IsKC (X * Y - Y * X) := by sorry
