-- Prove2me | Theorems.hex_c8.hex_a1.Thm_GlobalTheory_LinearPartIteration_coeff_part
-- name    : GlobalTheory.LinearPartIteration.coeff_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:13.382948+00:00
-- url     : https://prove2.me/theorems/c8a1dab5-fb77-561d-928f-8d5bf5bf00c7
-- title:
--   Linear Part Iteration: coeff part
-- statement:
--   The Linear Part Iteration construction uses the coeff part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IterateLinearPart.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IterateLinearPart.lean#L20-L21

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

theorem GlobalTheory.LinearPartIteration.coeff_part (F : MvPowerSeries (Fin d) R) (j : Fin d) (α : Fin d →₀ ℕ) :
    coeff α (part F j) = if ∀ k < j, α k = 0 then coeff (α + Finsupp.single j 1) F else 0 := by sorry
