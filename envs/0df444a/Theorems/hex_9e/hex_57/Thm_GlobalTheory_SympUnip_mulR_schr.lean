-- Prove2me | Theorems.hex_9e.hex_57.Thm_GlobalTheory_SympUnip_mulR_schr
-- name    : GlobalTheory.SympUnip.mulR_schr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:09:46.752569+00:00
-- url     : https://prove2.me/theorems/9e57633c-6b2d-5395-9710-e3f1354a7b71
-- title:
--   Symp Unip: mul R schr
-- statement:
--   The Symp Unip construction uses the mul R schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForUnipotentMatrix.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForUnipotentMatrix.lean#L46-L56

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_7b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympUnip
open GlobalTheory.SympChange GlobalTheory.AdelicSvNQuad GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic
variable {R κ : Type} [CommRing R] [Fintype κ]

theorem GlobalTheory.SympUnip.mulR_schr [Invertible (2 : R)] {K : Type} [Field K] [Algebra K R] [DecidableEq κ] (χ : AddChar R ℂ)
    (S : Matrix κ κ K) (hS : Sᵀ = S) (w : (κ → R) × (κ → R)) (φ : (κ → R) → ℂ) :
    mulR χ (⅟2) (-S.map (algebraMap K R)) (schr χ w φ) =
      schr χ (spAct (unipM S) w) (mulR χ (⅟2) (-S.map (algebraMap K R)) φ) := by sorry
