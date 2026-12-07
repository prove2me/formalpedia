-- Prove2me | Theorems.hex_b8.hex_74.Thm_GlobalTheory_CuspDbl_isRegFam_doubled
-- name    : GlobalTheory.CuspDbl.isRegFam_doubled
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:27:34.100572+00:00
-- url     : https://prove2.me/theorems/b874dcfd-cb8c-5582-a2b5-e39b46952502
-- title:
--   Cusp Dbl: is Reg Fam doubled
-- statement:
--   The Cusp Dbl construction uses the is Reg Fam doubled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtLeTwoMulQht.lean#L136-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtLeTwoMulQht.lean#L136-L185

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicHeightBlockDiagonalEmbeddingLeMul
import Definitions.hex_c0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHtLeTwoMulQht
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.CuspDbl
open Metric

theorem GlobalTheory.CuspDbl.isRegFam_doubled : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (W : Spc F E n)
    (W₂ : Spc F E (n + n)), W₂.J = dblGram finSumFinEquiv W.J →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∀ f : ℂ → UA σ W₂.J → ℂ, (∀ s : ℂ, (n : ℝ) / 2 < s.re →
      GlobalTheory.AutomorphicL2Unitary.LeftInv ((siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) ⊓ ratU σ W₂.J) (f s) ∧ ∀ g, GlobalTheory.Eis.CosetConv (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J) (f s) g) →
    ∀ Ei : ℂ → UA σ W₂.J → ℂ, (∀ s : ℂ, (n : ℝ) / 2 < s.re → ∀ g, Ei s g = GlobalTheory.Eis.cosetSum (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J) (f s) g) →
    (∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → UA σ W₂.J → ℂ), 0 < r ∧
        (∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → ∀ g, H s g = (s - s₁) ^ k * Ei s g) ∧
        (∀ g, DifferentiableOn ℂ (fun s => H s g) (Metric.ball s₁ r)) ∧
        ContinuousOn (fun x : ℂ × UA σ W₂.J => H x.1 x.2) (Metric.ball s₁ r ×ˢ Set.univ) ∧
        ∃ (C : ℝ) (N : ℕ), ∀ s ∈ Metric.ball s₁ r, ∀ g, ‖H s g‖ ≤ C * (ht g : ℝ) ^ N) →
    ∀ (s₀ : ℂ) (Ψ : UA σ W₂.J → ℂ), (∀ g, GlobalTheory.Cont.HolValueAt (fun s => GlobalTheory.Eis.cosetSum (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J) (f s) g) s₀ (Ψ g)) →
    ∀ w : UA σ W.J → ℂ, Continuous w → (∀ x, ‖w x‖ = 1) → (∀ γ ∈ ratU σ W.J, ∀ x, w (γ * x) = w x) →
      GlobalTheory.CuspDbl.IsRegFam (fun h : UA σ W.J => (qht h : ℝ)) s₀
        (fun s h h' => (if s = s₀ then Ψ (i (h, h')) else Ei s (i (h, h'))) * w h') := by sorry
