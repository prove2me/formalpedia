-- Prove2me | Theorems.hex_74.hex_17.Thm_GlobalTheory_UnitaryCharRot_upperUnip_neg
-- name    : GlobalTheory.UnitaryCharRot.upperUnip_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:29.715856+00:00
-- url     : https://prove2.me/theorems/7417da37-2ad9-5aca-a119-9983f6793839
-- title:
--   Unitary Char Rot: upper Unip neg
-- statement:
--   The Unitary Char Rot construction uses the upper Unip neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L46-L49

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

theorem GlobalTheory.UnitaryCharRot.upperUnip_neg (u : ℝ) : upperUnip u * upperUnip (-u) = 1 := by sorry
