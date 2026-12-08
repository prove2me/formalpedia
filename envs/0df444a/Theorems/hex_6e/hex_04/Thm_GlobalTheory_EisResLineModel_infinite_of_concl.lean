-- Prove2me | Theorems.hex_6e.hex_04.Thm_GlobalTheory_EisResLineModel_infinite_of_concl
-- name    : GlobalTheory.EisResLineModel.infinite_of_concl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:36:14.095529+00:00
-- url     : https://prove2.me/theorems/6e04b546-cfee-5243-8a04-acfd187b4758
-- title:
--   Eis Res Line Model: infinite of concl
-- statement:
--   The Eis Res Line Model construction uses the infinite of concl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InfiniteOfConcl.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InfiniteOfConcl.lean#L63-L78

import Mathlib
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_7d.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsModerateFormAdd_0a888950bd7c33e7
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchGlue
import Definitions.hex_49.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InfiniteOfConcl_17e4a411c4f12ceb
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisResLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.EisResLineModel.infinite_of_concl {ι : Type} (n : ℕ) (c : ι → ℝ) (hc : ∀ i, 0 < c i) {R : ℂ} (hR : R ≠ 0)
    (h : Tendsto (fun s : ℂ => (s - ((n : ℂ) - 1) / 2) * ∑' t : ι, (c t : ℂ) ^ (s + ((n : ℂ) - 1) / 2))
      (𝓝[{s : ℂ | ((n : ℝ) - 1) / 2 < s.re}] (((n : ℂ) - 1) / 2)) (𝓝 R)) : Infinite ι := by sorry
