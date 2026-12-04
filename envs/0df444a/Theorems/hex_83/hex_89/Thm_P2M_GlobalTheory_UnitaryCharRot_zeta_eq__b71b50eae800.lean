-- Prove2me | Theorems.hex_83.hex_89.Thm_P2M_GlobalTheory_UnitaryCharRot_zeta_eq__b71b50eae800
-- name    : P2M_GlobalTheory_UnitaryCharRot_zeta_eq__b71b50eae800
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:53.98547+00:00
-- url     : https://prove2.me/theorems/838930f0-e19e-5775-a4e2-6396e0d93467
-- title:
--   P2 M Global Theory Unitary Char Rot zeta eq  b71b50eae800: P2 M Global Theory Unitary Char Rot zeta eq  b71b50eae800
-- statement:
--   The P2 M Global Theory Unitary Char Rot zeta eq  b71b50eae800 construction uses the P2 M Global Theory Unitary Char Rot zeta eq  b71b50eae800 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L74-L84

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

theorem P2M_GlobalTheory_UnitaryCharRot_zeta_eq__b71b50eae800 (x : ℝ) : (1 - 2 * I * x) / (1 + 2 * I * x) =
    (((1 - 4 * x ^ 2) / (1 + 4 * x ^ 2) : ℝ) : ℂ) - (((4 * x) / (1 + 4 * x ^ 2) : ℝ) : ℂ) * I := by sorry

alias «GlobalTheory».«UnitaryCharRot».«zeta_eq'» := P2M_GlobalTheory_UnitaryCharRot_zeta_eq__b71b50eae800
