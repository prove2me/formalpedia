-- Prove2me | Theorems.hex_d9.hex_47.Thm_GlobalTheory_GoodTop_mixTop_update_smul
-- name    : GlobalTheory.GoodTop.mixTop_update_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:55:12.722535+00:00
-- url     : https://prove2.me/theorems/d9477266-6b2c-5ba5-ad70-c3bdfe6ef53b
-- title:
--   Good Top: mix Top update smul
-- statement:
--   The Good Top construction uses the mix Top update smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffUpdateSmul.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffUpdateSmul.lean#L10-L31

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.GoodTop
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.mixTop_update_smul {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (K : Fin n → EndValuedForm11Coeffs n r) (j : Fin n)
    (t : ℂ) (L : EndValuedForm11Coeffs n r) :
    mixTop (Function.update K j (t • L)) = t * mixTop (Function.update K j L) := by sorry
