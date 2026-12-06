-- Prove2me | Theorems.hex_4c.hex_eb.Thm_GlobalTheory_EisRes_CentralEig_hasSum_foldr
-- name    : GlobalTheory.EisRes.CentralEig.hasSum_foldr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:51.14266+00:00
-- url     : https://prove2.me/theorems/4ceb234d-c5cf-5017-93be-942a1410c15b
-- title:
--   Central Eig: has Sum foldr
-- statement:
--   The Central Eig construction uses the has Sum foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinResidueHolomorphicRegionTwo.lean#L71-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinResidueHolomorphicRegionTwo.lean#L71-L103

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegion
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_4c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuous
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactRightTranslate
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_82.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegionTwo
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRes GlobalTheory.EisRes.CentralEig
open GlobalTheory.UAut GlobalTheory.WeakHolFamily
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.EisRes.CentralEig.hasSum_foldr (hCM : IsCMExt F E σ) {ι : Type} (t : ι → GAd σ J) {f Φ : GAd σ J → ℂ} {w : GAd σ J → ℝ}
    (hf : IsSm σ J f)
    (hb : ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) → ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖l.foldr lineDer f g‖ ≤ C * w g)
    (hw : ∀ C : Set (GAd σ J), IsCompact C → ∃ K : ℝ, ∀ γ g, g ∈ C → w (γ * g) ≤ K * w γ)
    (hs : ∀ g, Summable fun i => w (t i * g)) (hΦ : ∀ g, HasSum (fun i => f (t i * g)) (Φ g)) :
    ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) → ∀ g,
      HasSum (fun i => l.foldr lineDer f (t i * g)) (l.foldr lineDer Φ g)
  := by sorry
