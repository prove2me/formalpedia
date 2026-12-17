-- Prove2me | Theorems.hex_b8.hex_0b.Thm_GlobalTheory_FibreSpan_sum_divisible_eq_sum_mul
-- name    : GlobalTheory.FibreSpan.sum_divisible_eq_sum_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:26:47.188484+00:00
-- url     : https://prove2.me/theorems/b80bad40-2b49-54c1-b486-0ca991094a95
-- title:
--   Fibre Span: sum divisible eq sum mul
-- statement:
--   The Fibre Span construction uses the sum divisible eq sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreCechCocycleInTangentSpan.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreCechCocycleInTangentSpan.lean#L25-L28

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_c3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLogDerivativeCechCocycleStatement
import Definitions.hex_8f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIndependenceLogDerivativesClosedFibreStatement
import Definitions.hex_ca.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreCechCocyclesCombinationCoefficientNonStatement
import Definitions.hex_f0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealElementPullbackClosedFibreZeroStatement
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreCechCocycleInTangentSpan
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open GlobalTheory GlobalTheory.FibreSpan

theorem GlobalTheory.FibreSpan.sum_divisible_eq_sum_mul {R : Type} [CommRing R] {n : ℕ} (a : R) (x F : Fin n → R) :
    ∑ b, -(a * x b) * F b = -a * ∑ b, x b * F b := by sorry
