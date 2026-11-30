-- Prove2me | Theorems.hex_93.hex_9a.Thm_GlobalTheory_MixedDiscriminant_exists_basis
-- name    : GlobalTheory.MixedDiscriminant.exists_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:50.100697+00:00
-- url     : https://prove2.me/theorems/939a031c-f347-417d-9a08-a527994ab5f6
-- title:
--   Mixed Discriminant: exists basis
-- statement:
--   The Mixed Discriminant construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L102-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L102-L116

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

theorem GlobalTheory.MixedDiscriminant.exists_basis {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, ‖P.det‖ = 1 ∧
      ∏ i, gnorm G (fun a => P a i) ^ 2 = G.det.re := by sorry
