-- Prove2me | Theorems.hex_ce.hex_c2.Thm_GlobalTheory_SteepMult_AdPCasimir_sum_adP_mul_adP
-- name    : GlobalTheory.SteepMult.AdPCasimir.sum_adP_mul_adP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:31.36357+00:00
-- url     : https://prove2.me/theorems/cec24726-bbbf-5b99-95ce-1956a8e94635
-- title:
--   Ad PCasimir: sum ad P mul ad P
-- statement:
--   The Ad PCasimir construction uses the sum ad P mul ad P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L45-L62

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.AdPCasimir
variable {R S : ℕ}

theorem GlobalTheory.SteepMult.AdPCasimir.sum_adP_mul_adP (R S : ℕ) (z w : NC R S) :
    ∑ a : Ix R S, ∑ b : Ix R S, (if sameBlock a b then
      ∑ y : NC R S, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0)
      = if z = w then ((R + S : ℕ) : ℂ) else 0 := by sorry
