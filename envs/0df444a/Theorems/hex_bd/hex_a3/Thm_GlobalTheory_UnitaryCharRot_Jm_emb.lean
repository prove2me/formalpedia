-- Prove2me | Theorems.hex_bd.hex_a3.Thm_GlobalTheory_UnitaryCharRot_Jm_emb
-- name    : GlobalTheory.UnitaryCharRot.Jm_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:16.730489+00:00
-- url     : https://prove2.me/theorems/bda347e1-c1c5-567c-9f01-2772b19e0994
-- title:
--   Unitary Char Rot: Jm emb
-- statement:
--   The Unitary Char Rot construction uses the Jm emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L118-L121

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem GlobalTheory.UnitaryCharRot.Jm_emb : Jm R S * emb i0 j0 = emb i0 j0 * signatureOneOneForm := by sorry
