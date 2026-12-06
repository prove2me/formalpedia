-- Prove2me | Theorems.hex_4d.hex_55.Thm_GlobalTheory_ThK_PlaneEv_Clo_Dop_comm
-- name    : GlobalTheory.ThK.PlaneEv.Clo.Dop_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:30:56.711542+00:00
-- url     : https://prove2.me/theorems/4d55981d-f469-5957-86d1-23c7656a09f6
-- title:
--   Clo: Dop comm
-- statement:
--   The Clo construction uses the Dop comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L96-L104

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.PlaneEv.Clo.Dop_comm (hD : HasDH F κ) (a b a' b' : κ → mixedEmbedding.mixedSpace F) :
    Dop hD a b * Dop hD a' b' - Dop hD a' b' * Dop hD a b =
      algebraMap ℂ (Module.End ℂ (SInf F κ))
        (-(2 * Real.pi * Complex.I * (((trL b' a : ℝ) : ℂ) - ((trL b a' : ℝ) : ℂ)))) := by sorry
