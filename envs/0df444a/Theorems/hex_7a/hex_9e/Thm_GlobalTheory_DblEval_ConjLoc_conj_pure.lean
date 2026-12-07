-- Prove2me | Theorems.hex_7a.hex_9e.Thm_GlobalTheory_DblEval_ConjLoc_conj_pure
-- name    : GlobalTheory.DblEval.ConjLoc.conj_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:42.410046+00:00
-- url     : https://prove2.me/theorems/7a9e32b7-8e1b-58b5-af48-79742640ca4a
-- title:
--   Conj Loc: conj pure
-- statement:
--   The Conj Loc construction uses the conj pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjLocalOperator.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjLocalOperator.lean#L50-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperator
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.DblEval GlobalTheory.DblEval.ConjLoc
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DblEval.ConjLoc.conj_pure {κ : Type} [Fintype κ] (f : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) (x : κ → AF F) :
    starRingEnd ℂ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ x) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (conjSchR κ f) (fun v y => starRingEnd ℂ (φ v y)) x := by sorry
