-- Prove2me | Theorems.hex_d5.hex_64.Thm_GlobalTheory_UnipCT_conj_mem_unipSet
-- name    : GlobalTheory.UnipCT.conj_mem_unipSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:02.485851+00:00
-- url     : https://prove2.me/theorems/d5644db6-5a93-52a8-b837-100b2f80d988
-- title:
--   Unip CT: conj mem unip Set
-- statement:
--   The Unip CT construction uses the conj mem unip Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingIntegral.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingIntegral.lean#L18-L41

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_4c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingIntegral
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipCT.conj_mem_unipSet {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} (H : Plane E n n₁) (g : UA σ W.J)
    (g₁ : UA σ W₁.J) (hx : mat g *ᵥ incV F H.x = incV F H.x) (hι : mat g * incM F H.ι = incM F H.ι * mat g₁)
    (u : UA σ W.J) (hu : u ∈ unipSet σ W H) : g⁻¹ * u * g ∈ unipSet σ W H := by sorry
