-- Prove2me | Theorems.hex_92.hex_49.Thm_GlobalTheory_InertZeta_DualLat_IntT_vecMul
-- name    : GlobalTheory.InertZeta.DualLat.IntT.vecMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T16:52:09.224296+00:00
-- url     : https://prove2.me/theorems/92492098-e469-4642-9c0a-2f5e8c86c422
-- title:
--   Int T: vec Mul
-- statement:
--   The Int T construction uses the vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DualInterEqSum.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DualInterEqSum.lean#L31-L35

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_3b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DualInterEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta GlobalTheory.InertZeta.DualLat
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {N : ℕ}

theorem GlobalTheory.InertZeta.DualLat.IntT.vecMul {t : L} {M : Matrix (Fin N) (Fin N) L} {x : Fin N → L} (hx : IntT t x) (hM : IsInt M) :
    IntT t (x ᵥ* M) := by sorry
