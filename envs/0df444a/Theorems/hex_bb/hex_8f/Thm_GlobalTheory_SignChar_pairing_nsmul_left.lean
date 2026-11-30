-- Prove2me | Theorems.hex_bb.hex_8f.Thm_GlobalTheory_SignChar_pairing_nsmul_left
-- name    : GlobalTheory.SignChar.pairing_nsmul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T20:15:53.030375+00:00
-- url     : https://prove2.me/theorems/bb8fcadc-4b0f-4e50-bf6f-c22f7a2c06bc
-- title:
--   Sign Char: pairing nsmul left
-- statement:
--   The Sign Char construction uses the pairing nsmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PairingNsmulRight.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PairingNsmulRight.lean#L31-L39

import Mathlib
import Definitions.hex_ea.hex_de.Def_ReciprocityTheory_DualLattices_EvenTwoEvaluationSign
import Definitions.hex_30.hex_25.Def_ReciprocityTheory_DualLattices_IsPairingValueAddRight
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingNsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
noncomputable section
open GlobalTheory
open GlobalTheory.SignChar
variable {R₀ : Type} [CommRing R₀]
variable (B : BX R₀) {R : LAlg R₀}

theorem GlobalTheory.SignChar.pairing_nsmul_left (N : ℕ) (x y : B.G R) (z : (R : Type)ˣ) (h : B.IsPairing N x y z)
    (n : ℕ) : B.IsPairing N (n • x) y (z ^ n) := by sorry
