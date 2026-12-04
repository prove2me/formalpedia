-- Prove2me | Theorems.hex_54.hex_20.Thm_GlobalTheory_LinearPartIteration_coeff_X_mul_part
-- name    : GlobalTheory.LinearPartIteration.coeff_X_mul_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:33:54.445439+00:00
-- url     : https://prove2.me/theorems/5420040f-de1a-565b-875e-e5acb8606096
-- title:
--   Linear Part Iteration: coeff X mul part
-- statement:
--   The Linear Part Iteration construction uses the coeff X mul part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IterateLinearPart.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IterateLinearPart.lean#L28-L46

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_bf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMulStatement
import Definitions.hex_38.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterateLinearPart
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
open MvPowerSeries
open GlobalTheory GlobalTheory.LinearPartIteration
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.LinearPartIteration.coeff_X_mul_part (F : MvPowerSeries (Fin d) R) (j : Fin d) (β : Fin d →₀ ℕ) :
    coeff β (X j * part F j) = if β j ≠ 0 ∧ ∀ k < j, β k = 0 then coeff β F else 0 := by sorry
