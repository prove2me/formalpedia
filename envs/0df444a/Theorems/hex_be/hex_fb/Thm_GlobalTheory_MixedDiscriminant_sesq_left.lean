-- Prove2me | Theorems.hex_be.hex_fb.Thm_GlobalTheory_MixedDiscriminant_sesq_left
-- name    : GlobalTheory.MixedDiscriminant.sesq_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:05.728838+00:00
-- url     : https://prove2.me/theorems/befbd657-bf1e-5a97-83b0-171f614fcb6c
-- title:
--   Mixed Discriminant: sesq left
-- statement:
--   The Mixed Discriminant construction uses the sesq left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L31-L39

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}

theorem GlobalTheory.MixedDiscriminant.sesq_left {F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hF : IsSesq F) (v w : Fin n → ℂ) :
    F v w = ∑ a, v a * F (Pi.single a 1) w := by sorry
