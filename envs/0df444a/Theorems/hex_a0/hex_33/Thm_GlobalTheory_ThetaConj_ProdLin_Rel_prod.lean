-- Prove2me | Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
-- name    : GlobalTheory.ThetaConj.ProdLin.Rel.prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:00.557597+00:00
-- url     : https://prove2.me/theorems/a033287f-4dc1-596e-bbbf-27aacbf737dc
-- title:
--   Rel: prod
-- statement:
--   The Rel construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjProdCompLinearFormsOfCoeffConj.lean#L116-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjProdCompLinearFormsOfCoeffConj.lean#L116-L124

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj GlobalTheory.ThetaConj.ProdLin
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : I → E}
  {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}

theorem GlobalTheory.ThetaConj.ProdLin.Rel.prod {ι : Type} (s : Finset ι) {F F' : ι → E → ℂ} (h : ∀ i, Rel v M ρ (F i) (F' i)) :
    Rel v M ρ (fun z => ∏ i ∈ s, F i z) (fun z => ∏ i ∈ s, F' i z) := by sorry
