-- Prove2me | Theorems.hex_93.hex_4f.Thm_GlobalTheory_WeylFour_norm_eInf
-- name    : GlobalTheory.WeylFour.norm_eInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:34.242321+00:00
-- url     : https://prove2.me/theorems/934f0d7d-f635-5ce6-a837-9d5c0f405b60
-- title:
--   Weyl Four: norm e Inf
-- statement:
--   The Weyl Four construction uses the norm e Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegral.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegral.lean#L35-L39

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSchwartzTraceFourierBijective
import Definitions.hex_1a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegral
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.WeylFour

theorem GlobalTheory.WeylFour.norm_eInf {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (x y : κ → mixedEmbedding.mixedSpace F) : ‖eInf x y‖ = 1 := by sorry
