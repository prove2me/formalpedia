-- Prove2me | Theorems.hex_da.hex_14.Thm_GlobalTheory_ThKTorus_Scale_dot_blkScale
-- name    : GlobalTheory.ThKTorus.Scale.dot_blkScale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:17:59.382515+00:00
-- url     : https://prove2.me/theorems/da14afa5-d89d-5215-9894-2a577e9d65f2
-- title:
--   Scale: dot blk Scale
-- statement:
--   The Scale construction uses the dot blk Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFrameBlockEigenRelation.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFrameBlockEigenRelation.lean#L61-L65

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

theorem GlobalTheory.ThKTorus.Scale.dot_blkScale (t : Fin q → ℝ) (ht : ∀ i, t i ≠ 0) (x y : κ → AF F) :
    blkScale blk (fun i => (t i)⁻¹) x ⬝ᵥ blkScale blk t y = x ⬝ᵥ y := by sorry
