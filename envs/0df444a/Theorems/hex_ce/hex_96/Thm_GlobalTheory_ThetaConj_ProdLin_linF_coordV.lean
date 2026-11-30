-- Prove2me | Theorems.hex_ce.hex_96.Thm_GlobalTheory_ThetaConj_ProdLin_linF_coordV
-- name    : GlobalTheory.ThetaConj.ProdLin.linF_coordV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:58:49.15883+00:00
-- url     : https://prove2.me/theorems/ce96ab63-88bb-524d-963a-f7f206310063
-- title:
--   Prod Lin: lin F coord V
-- statement:
--   The Prod Lin construction uses the lin F coord V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjProdCompLinearFormsOfCoeffConj.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjProdCompLinearFormsOfCoeffConj.lean#L149-L152

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConj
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

theorem GlobalTheory.ThetaConj.ProdLin.linF_coordV (D : D7) {N N' : ℕ} (l : VC D N N') (k : D.what₂.Tau × Fin N' × Fin N) :
    linF D l (coordV D k) = l k.1 k.2.1 k.2.2 := by sorry
