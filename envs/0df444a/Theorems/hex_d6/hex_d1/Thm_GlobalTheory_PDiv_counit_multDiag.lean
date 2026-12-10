-- Prove2me | Theorems.hex_d6.hex_d1.Thm_GlobalTheory_PDiv_counit_multDiag
-- name    : GlobalTheory.PDiv.counit_multDiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:11:37.983645+00:00
-- url     : https://prove2.me/theorems/d6d1694d-9138-51e4-8fd4-d1d07b504fca
-- title:
--   PDiv: counit mult Diag
-- statement:
--   The PDiv construction uses the counit mult Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L44-L49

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

theorem GlobalTheory.PDiv.counit_multDiag (i : ℕ) (c : A ⊗[R] A) :
    counit (R := R) (multDiag R A i c) = valZero R A c := by sorry
