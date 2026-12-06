-- Prove2me | Theorems.hex_97.hex_c5.Thm_GlobalTheory_ThK_PlaneEv_Clo_trL_of_isPl_ins0
-- name    : GlobalTheory.ThK.PlaneEv.Clo.trL_of_isPl_ins0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:28:27.845179+00:00
-- url     : https://prove2.me/theorems/97c5fc5a-5f8b-5aa9-a67f-95aab85b15d7
-- title:
--   Clo: tr L of is Pl ins0
-- statement:
--   The Clo construction uses the tr L of is Pl ins0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L126-L132

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)

theorem GlobalTheory.ThK.PlaneEv.Clo.trL_of_isPl_ins0 (γ : Fin n × Fin d → mixedEmbedding.mixedSpace F) (hγ : IsPl hd γ)
    (b₁ : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F) : trL (ins0 hd b₁) γ = 0 := by sorry
