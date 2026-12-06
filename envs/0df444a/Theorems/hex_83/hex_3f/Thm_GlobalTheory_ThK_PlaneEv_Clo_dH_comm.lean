-- Prove2me | Theorems.hex_83.hex_3f.Thm_GlobalTheory_ThK_PlaneEv_Clo_dH_comm
-- name    : GlobalTheory.ThK.PlaneEv.Clo.dH_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:30:48.009648+00:00
-- url     : https://prove2.me/theorems/833f7a62-45c1-501d-a612-07764500bf72
-- title:
--   Clo: d H comm
-- statement:
--   The Clo construction uses the d H comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L50-L58

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_Mem_Lift_dH_comm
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

theorem GlobalTheory.ThK.PlaneEv.Clo.dH_comm (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (hf : ContDiff ℝ 2 f)
    (a b a' b' x : κ → mixedEmbedding.mixedSpace F) :
    dH a b (dH a' b' f) x - dH a' b' (dH a b f) x =
      -(2 * Real.pi * Complex.I * (((trL b' a : ℝ) : ℂ) - ((trL b a' : ℝ) : ℂ))) * f x := by sorry
