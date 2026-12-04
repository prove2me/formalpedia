-- Prove2me | Theorems.hex_b1.hex_d6.Thm_GlobalTheory_UnitaryCharRot_rot_eq
-- name    : GlobalTheory.UnitaryCharRot.rot_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:28.247034+00:00
-- url     : https://prove2.me/theorems/b1d66566-0efe-5d38-8447-bb8a2a2d9e0d
-- title:
--   Unitary Char Rot: rot eq
-- statement:
--   The Unitary Char Rot construction uses the rot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L86-L94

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

theorem GlobalTheory.UnitaryCharRot.rot_eq (x : ℝ) : upperUnip x * lowerUnip (2 * x / (1 + 4 * x ^ 2)) * upperUnip x =
    !![(1 + 2 * I * x) / (1 - 2 * I * x), 0; 0, (1 - 2 * I * x) / (1 + 2 * I * x)] := by sorry
