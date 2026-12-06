-- Prove2me | Theorems.hex_ab.hex_49.Thm_GlobalTheory_SympUnip_mulR_neg
-- name    : GlobalTheory.SympUnip.mulR_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:07:26.720927+00:00
-- url     : https://prove2.me/theorems/ab497640-d6d1-5fcd-9ea5-ab30fa9ec77d
-- title:
--   Symp Unip: mul R neg
-- statement:
--   The Symp Unip construction uses the mul R neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForUnipotentMatrix.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForUnipotentMatrix.lean#L29-L33

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_7b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrix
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

theorem GlobalTheory.SympUnip.mulR_neg (χ : AddChar R ℂ) (h : R) (A : Matrix κ κ R) (φ : (κ → R) → ℂ) :
    mulR χ h (-A) (mulR χ h A φ) = φ := by sorry
