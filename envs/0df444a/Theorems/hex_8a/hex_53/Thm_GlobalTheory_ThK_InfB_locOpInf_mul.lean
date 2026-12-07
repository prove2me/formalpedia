-- Prove2me | Theorems.hex_8a.hex_53.Thm_GlobalTheory_ThK_InfB_locOpInf_mul
-- name    : GlobalTheory.ThK.InfB.locOpInf_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:22.216365+00:00
-- url     : https://prove2.me/theorems/8a5331ec-fa8b-5d9d-b8ec-80165d603322
-- title:
--   Inf B: loc Op Inf mul
-- statement:
--   The Inf B construction uses the loc Op Inf mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocOpInfMul.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocOpInfMul.lean#L21-L33

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.InfB.locOpInf_mul {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {om : Rep σ X W}
    (hex : ∀ g ∈ UAt σ X (evI F), ∀ f : SInf F (Fin n × Fin d), ∃ f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (g, 1)) f f₁)
    (hpres : ∀ x, ∀ Φ ∈ schA F (Fin n × Fin d), om x Φ ∈ schA F (Fin n × Fin d))
    {g h : UA σ X.J} (hg : g ∈ UAt σ X (evI F)) (hh : h ∈ UAt σ X (evI F)) (f : SInf F (Fin n × Fin d)) :
    locOpInf (om (g * h, 1)) f = locOpInf (om (g, 1)) (locOpInf (om (h, 1)) f) := by sorry
