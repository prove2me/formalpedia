-- Prove2me | Theorems.hex_79.hex_71.Thm_GlobalTheory_T_doubling_pair_compatible_embedding
-- name    : GlobalTheory.T.doubling_pair_compatible_embedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:30.4233+00:00
-- url     : https://prove2.me/theorems/797106d1-b617-5867-a8fc-f4600dbb6c61
-- title:
--   T: doubling pair compatible embedding
-- statement:
--   The T construction uses the doubling pair compatible embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointGenericFibreRangeStatement.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointGenericFibreRangeStatement.lean#L10-L17

import Mathlib
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointGenericFibreRange
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_c3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointGenericFibreRangeStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubling_pair_compatible_embedding : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ →
    ∀ X₂ : Spc F E (n + n), X₂.J = dblGram finSumFinEquiv X.J →
    ∀ i : UA σ X.J × UA σ X.J →* UA σ X₂.J, (∀ g g', mat (i (g, g')) = blkMat finSumFinEquiv (mat g) (mat g')) →
    ∀ (Mb : Model σ X₂ W) (χ χ' : Chr F E) (omb : Rep σ X₂ W) (r₂ s₂ : ℕ), IsPair B Mb χ χ' omb r₂ s₂ r₁ s₁ → IsBoxCo M.co Mb.co →
    ∀ φ₁ ∈ schA F (Fin n × Fin d), ∀ φ₂ ∈ schA F (Fin n × Fin d), ∀ (g₁ g₂ : UA σ X.J) (h : UA σ W.J), ∃ a : ℂ,
      omb (i (g₁, g₂), h) (bx φ₁ (cj φ₂)) = a • bx (om (g₁, h) φ₁) (cj (om (g₂, h) φ₂)) := by sorry
