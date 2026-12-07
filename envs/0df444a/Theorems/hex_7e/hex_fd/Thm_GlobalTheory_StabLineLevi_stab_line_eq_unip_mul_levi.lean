-- Prove2me | Theorems.hex_7e.hex_fd.Thm_GlobalTheory_StabLineLevi_stab_line_eq_unip_mul_levi
-- name    : GlobalTheory.StabLineLevi.stab_line_eq_unip_mul_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:44:08.644853+00:00
-- url     : https://prove2.me/theorems/7efd06a5-22ee-5f84-8406-4eac799d5325
-- title:
--   Stab Line Levi: stab line eq unip mul levi
-- statement:
--   The Stab Line Levi construction uses the stab line eq unip mul levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L201-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L201-L325

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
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
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix

theorem GlobalTheory.StabLineLevi.stab_line_eq_unip_mul_levi : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n d₁ : ℕ} (W : Spc F E n) (W₁ : Spc F E d₁) (H' : Plane E n d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ (p : UA σ W.J) (t : (AE F E)ˣ), mat p *ᵥ incV F H'.x = t.1 • incV F H'.x →
    ∃ n ∈ unip σ W H', ∃ m₁ : UA σ W.J, IsLevi (W₁ := W₁) H' t 1 m₁ ∧ ∃ (h₁ : UA σ W₁.J) (m₂ : UA σ W.J),
      IsLevi (W₁ := W₁) H' 1 h₁ m₂ ∧ p = n * m₁ * m₂ := by sorry
