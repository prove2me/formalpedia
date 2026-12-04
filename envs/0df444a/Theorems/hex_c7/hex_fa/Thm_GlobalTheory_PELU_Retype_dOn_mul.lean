-- Prove2me | Theorems.hex_c7.hex_fa.Thm_GlobalTheory_PELU_Retype_dOn_mul
-- name    : GlobalTheory.PELU.Retype.dOn_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:45:46.486859+00:00
-- url     : https://prove2.me/theorems/c7fa2219-699a-58bf-8131-c3c264295076
-- title:
--   Retype: d On mul
-- statement:
--   The Retype construction uses the d On mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L44-L48

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstantStatement
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemisimpleRingOfPosFormAdjointClosedStatement
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.PELU GlobalTheory.PELU.Retype
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.PELU.Retype.dOn_mul {l n p : Type} [Fintype n] (f : E → Matrix l n ℂ) (g : E → Matrix n p ℂ) {s : Set E}
    (hf : ∀ i j, DifferentiableOn ℂ (fun b => f b i j) s) (hg : ∀ i j, DifferentiableOn ℂ (fun b => g b i j) s)
    (i : l) (j : p) : DifferentiableOn ℂ (fun b => (f b * g b) i j) s := by sorry
