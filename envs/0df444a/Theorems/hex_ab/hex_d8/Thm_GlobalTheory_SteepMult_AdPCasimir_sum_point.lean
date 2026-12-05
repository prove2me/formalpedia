-- Prove2me | Theorems.hex_ab.hex_d8.Thm_GlobalTheory_SteepMult_AdPCasimir_sum_point
-- name    : GlobalTheory.SteepMult.AdPCasimir.sum_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:23.151283+00:00
-- url     : https://prove2.me/theorems/abd8a724-3d92-5bf9-80be-2089aafa2c1d
-- title:
--   Ad PCasimir: sum point
-- statement:
--   The Ad PCasimir construction uses the sum point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L21-L38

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

theorem GlobalTheory.SteepMult.AdPCasimir.sum_point (p q : Ix R S × Ix R S) (c d : ℂ) :
    ∑ y : NC R S, (if y.1 = p then c else 0) * (if y.1 = q then d else 0)
      = if ¬ sameBlock p.1 p.2 ∧ p = q then c * d else 0 := by sorry
