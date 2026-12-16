-- Prove2me | Theorems.hex_8a.hex_7d.Thm_GlobalTheory_ThKTorus_Scale_prod_inv_mul
-- name    : GlobalTheory.ThKTorus.Scale.prod_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:51:36.623429+00:00
-- url     : https://prove2.me/theorems/8a7dd84c-f36f-5403-b32c-1bfe99183287
-- title:
--   Scale: prod inv mul
-- statement:
--   The Scale construction uses the prod inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFrameBlockEigenRelation.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFrameBlockEigenRelation.lean#L42-L48

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlocksEvaluationStatement
import Definitions.hex_3a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlockEigenRelation
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.Scale
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ)

theorem GlobalTheory.ThKTorus.Scale.prod_inv_mul (t : Fin q → ℝ) (ht : ∀ i, t i ≠ 0) (j : κ) :
    (∏ i, if j ∈ blk i then tAd F (t i)⁻¹ else 1) * (∏ i, if j ∈ blk i then tAd F (t i) else 1) = 1 := by sorry
