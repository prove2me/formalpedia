-- Prove2me | Theorems.hex_c7.hex_86.Thm_GlobalTheory_TorusHeight_opNorm_le_of_shape
-- name    : GlobalTheory.TorusHeight.opNorm_le_of_shape
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:14:39.607702+00:00
-- url     : https://prove2.me/theorems/c786d95e-5820-54ba-af46-ed941ecc4687
-- title:
--   Torus Height: op Norm le of shape
-- statement:
--   The Torus Height construction uses the op Norm le of shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetArchimedeanNormBound.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetArchimedeanNormBound.lean#L14-L37

import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetArchimedeanNormBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
noncomputable section
open GlobalTheory GlobalTheory.TorusHeight
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.TorusHeight.opNorm_le_of_shape {n q : ℕ} (X Y' : Matrix (Fin n) (Fin q) ℂ) (Y X' : Matrix (Fin q) (Fin n) ℂ)
    (d d' : Fin q → ℂ) {s : ℝ} (hs : 0 ≤ s) (hd : ∀ i, ‖d i‖ ≤ s) (hd' : ∀ i, ‖d' i‖ ≤ s) :
    (opNorm (1 + X * Matrix.diagonal d * Y + Y' * Matrix.diagonal d' * X') : ℝ) ≤
      1 + (‖X‖ * ‖Y‖ + ‖Y'‖ * ‖X'‖) * s := by sorry
