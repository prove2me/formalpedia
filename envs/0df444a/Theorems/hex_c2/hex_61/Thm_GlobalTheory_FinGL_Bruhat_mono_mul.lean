-- Prove2me | Theorems.hex_c2.hex_61.Thm_GlobalTheory_FinGL_Bruhat_mono_mul
-- name    : GlobalTheory.FinGL.Bruhat.mono_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:07:59.167463+00:00
-- url     : https://prove2.me/theorems/c261da33-8d10-4ce6-952d-aedb2512e485
-- title:
--   Bruhat: mono mul
-- statement:
--   The Bruhat construction uses the mono mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean#L22-L29

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Bruhat
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.FinGL.Bruhat.mono_mul (A : Matrix (Fin n) (Fin n) F) (m : Equiv.Perm (Fin n) × (Fin n → Fˣ)) (a c : Fin n) :
    (mono m * A) a c = m.2 (m.1.symm a) * A (m.1.symm a) c := by sorry
