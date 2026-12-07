-- Prove2me | Theorems.hex_95.hex_2b.Thm_GlobalTheory_SiegelTorusMat_eq_of_scales
-- name    : GlobalTheory.SiegelTorusMat.eq_of_scales
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:33.678373+00:00
-- url     : https://prove2.me/theorems/952b3515-08ed-5c69-8a52-4d5cc1a16ac1
-- title:
--   Siegel Torus Mat: eq of scales
-- statement:
--   The Siegel Torus Mat construction uses the eq of scales property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementArchimedeanMatrixForm.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementArchimedeanMatrixForm.lean#L11-L21

import Mathlib
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementArchimedeanMatrixForm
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
open GlobalTheory GlobalTheory.SiegelTorusMat

theorem GlobalTheory.SiegelTorusMat.eq_of_scales {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {X Y : Matrix (Fin n) (Fin q) ℂ}
    {P Q : Matrix (Fin q) (Fin n) ℂ} {d e : Fin q → ℂ} (hX : A * X = X * Matrix.diagonal d)
    (hY : A * Y = Y * Matrix.diagonal e) (hZ : A * (1 - X * P - Y * Q) = 1 - X * P - Y * Q) :
    A = 1 + X * Matrix.diagonal (fun i => d i - 1) * P + Y * Matrix.diagonal (fun i => e i - 1) * Q := by sorry
