-- Prove2me | Theorems.hex_99.hex_9e.Thm_GlobalTheory_SepPer_LongSum_long_sum
-- name    : GlobalTheory.SepPer.LongSum.long_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:33:54.877884+00:00
-- url     : https://prove2.me/theorems/999eace3-6e90-5391-91f3-fa8e4f018ded
-- title:
--   Long Sum: long sum
-- statement:
--   The Long Sum construction uses the long sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LongElementEmbeddingNorm.lean#L20-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LongElementEmbeddingNorm.lean#L20-L57

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSqUnitaryEmbeddingOrthogonalStatement
import Definitions.hex_e7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbeddingStatement
import Definitions.hex_67.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddingsStatement
import Definitions.hex_a4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeNormRationalTranslateStatement
import Definitions.hex_2f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LongElementEmbeddingNorm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.LongSum

theorem GlobalTheory.SepPer.LongSum.long_sum : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (Y V : HSp D) (d : HermitianOrthogonalExtensionData Y V 1 1) (A : Fr Y) (B : Fr V), Adapted d A B → ∀ (Λ : Lat Y) (x : GA D Y) (s : ℝ), IsSelfDualC Y Λ → 0 ≤ s → s ≤ 1 → Long θ A Λ x s → Long θ B (d.lat Λ fun _ => 1) (stabilizerEmbedding d x) s ∧ (∀ τ, nrm θ B (stabilizerEmbedding d x) τ (zv d) = 1) ∧ ∀ (γ : GA D V) z, γ ∈ GQ V → mt V γ *ᵥ ratV (zv d) = ratV z → ∀ τ, 1 ≤ nrm θ B (stabilizerEmbedding d x) τ z := by sorry
