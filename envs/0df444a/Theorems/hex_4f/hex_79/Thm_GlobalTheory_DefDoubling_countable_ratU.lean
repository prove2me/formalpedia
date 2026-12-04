-- Prove2me | Theorems.hex_4f.hex_79.Thm_GlobalTheory_DefDoubling_countable_ratU
-- name    : GlobalTheory.DefDoubling.countable_ratU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:12:59.903388+00:00
-- url     : https://prove2.me/theorems/4f79b4d5-5b70-58ec-adb6-331c0d4debf1
-- title:
--   Def Doubling: countable rat U
-- statement:
--   The Def Doubling construction uses the countable rat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAdeleE.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAdeleE.lean#L48-L59

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.DefDoubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.DefDoubling.countable_ratU : Countable (ratU σ J) := by sorry
