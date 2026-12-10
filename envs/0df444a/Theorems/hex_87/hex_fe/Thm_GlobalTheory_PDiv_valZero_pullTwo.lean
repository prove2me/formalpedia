-- Prove2me | Theorems.hex_87.hex_fe.Thm_GlobalTheory_PDiv_valZero_pullTwo
-- name    : GlobalTheory.PDiv.valZero_pullTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:19:23.682506+00:00
-- url     : https://prove2.me/theorems/87fe4e30-7e3b-59eb-8601-7624c4231343
-- title:
--   PDiv: val Zero pull Two
-- statement:
--   The PDiv construction uses the val Zero pull Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L37-L42

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_84.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoConvMulSymmetricCocycle
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnectingSumMultDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
open GlobalTheory
open GlobalTheory.PDiv
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]
  [IsCocomm R A] [IsCocomm R B]
omit [IsCocomm R A] [IsCocomm R B]

theorem GlobalTheory.PDiv.valZero_pullTwo (f : A →ₐc[R] B) (c : A ⊗[R] A) :
    valZero R B (pullbackTwo f c) = valZero R A c := by sorry
