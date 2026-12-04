-- Prove2me | Theorems.hex_68.hex_d5.Thm_GlobalTheory_UnitaryCharRot_inPlane_one
-- name    : GlobalTheory.UnitaryCharRot.inPlane_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:13.75779+00:00
-- url     : https://prove2.me/theorems/68d5cf79-5844-5260-98ad-069eed8fe0ce
-- title:
--   Unitary Char Rot: in Plane one
-- statement:
--   The Unitary Char Rot construction uses the in Plane one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L134-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L134-L134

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

theorem GlobalTheory.UnitaryCharRot.inPlane_one : inPlane i0 j0 1 = 1 := by sorry
