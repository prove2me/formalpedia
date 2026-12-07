-- Prove2me | Theorems.hex_57.hex_bc.Thm_GlobalTheory_T_weil_compact_line_action
-- name    : GlobalTheory.T.weil_compact_line_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:16:59.695932+00:00
-- url     : https://prove2.me/theorems/57bcce27-5c78-5bf1-b798-4584cf0a179b
-- title:
--   T: weil compact line action
-- statement:
--   The T construction uses the weil compact line action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilCompactLineActionStatement.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilCompactLineActionStatement.lean#L10-L16

import Mathlib
import Definitions.hex_1a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineAction
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ba.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineActionStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_compact_line_action : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ k ∈ KInf σ W B.emb, ∀ δ ∈ Lines σ W, ∃ ε ∈ Lines σ W, ∀ f ∈ M.Pol B.ψ B.emb,
      ∀ f₁ f₂ f₃ : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) f f₁ →
        ActsD (evI F) (fun t => om (1, δ (Multiplicative.ofAdd t))) f f₂ →
        Acts (evI F) (om (1, k)) f₂ f₃ → ActsD (evI F) (fun t => om (1, ε (Multiplicative.ofAdd t))) f₁ f₃ := by sorry
