-- Prove2me | Theorems.hex_59.hex_16.Thm_GlobalTheory_ThK_DescB_CTAdd_span_contInv
-- name    : GlobalTheory.ThK.DescB.CTAdd.span_contInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:44:07.871719+00:00
-- url     : https://prove2.me/theorems/59166fb6-03ee-5651-bfbf-096c0ed0b191
-- title:
--   CTAdd: span cont Inv
-- statement:
--   The CTAdd construction uses the span cont Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAdaptedGrowth.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAdaptedGrowth.lean#L18-L30

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantThetaStatement
import Definitions.hex_bc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDualStatement
import Definitions.hex_12.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotentStatement
import Definitions.hex_f7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedGrowth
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.CTAdd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.DescB.CTAdd.span_contInv {n : ℕ} {W : Spc F E n} (S : Set (UA σ W.J → ℂ))
    (hS : ∀ f ∈ S, Continuous f ∧ ∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h) :
    ∀ f ∈ Submodule.span ℂ S, Continuous f ∧ ∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h := by sorry
