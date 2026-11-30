-- Prove2me | Theorems.hex_5b.hex_be.Thm_GlobalTheory_SlopeGal_slope_sq_span_le
-- name    : GlobalTheory.SlopeGal.slope_sq_span_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:59:15.218125+00:00
-- url     : https://prove2.me/theorems/5bbe2cff-4229-5023-b4aa-291280cd7209
-- title:
--   Slope Gal: slope sq span le
-- statement:
--   The Slope Gal construction uses the slope sq span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L353-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L353-L448

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt

theorem GlobalTheory.SlopeGal.slope_sq_span_le {K K' V V' : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field K'] [NumberField K']
    [Algebra K K'] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V']
    [Module K' V'] [Module (𝓞 K') V'] [IsScalarTower (𝓞 K') K' V'] {N : (K →+* ℂ) → V → ℝ}
    {N' : (K' →+* ℂ) → V' → ℝ} (ι : V →ₛₗ[algebraMap K K'] V') (L : Submodule (𝓞 K) V) (hg : HasGram N)
    (hg' : HasGram N') (hc : ∀ σ x, N ((starRingEnd ℂ).comp σ) x = N σ x)
    (hli : ∀ (n : ℕ) (b : Fin n → V), LinearIndependent K b → LinearIndependent K' (fun k => ι (b k)))
    (hL : L.FG) (h0 : L ≠ ⊥) (hN : ∀ σ' x, N' σ' (ι x) = N (σ'.comp (algebraMap K K')) x) :
    (Submodule.span (𝓞 K') (ι '' (L : Set V))).FG ∧
      slope_sq N' (Submodule.span (𝓞 K') (ι '' (L : Set V))) ≤ slope_sq N L := by sorry
