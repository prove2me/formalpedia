-- Prove2me | Theorems.hex_8b.hex_91.Thm_GlobalTheory_UnitaryCharRot_Jm_diag
-- name    : GlobalTheory.UnitaryCharRot.Jm_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:24:14.004151+00:00
-- url     : https://prove2.me/theorems/8b9172f3-0510-557b-91fa-31b6ba32ffcb
-- title:
--   Unitary Char Rot: Jm diag
-- statement:
--   The Unitary Char Rot construction uses the Jm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L113-L115

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCharRot
open Complex
variable {R S : ℕ}
variable (i0 : Fin R) (j0 : Fin S)

theorem GlobalTheory.UnitaryCharRot.Jm_diag : Jm R S = Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1)) := by sorry
