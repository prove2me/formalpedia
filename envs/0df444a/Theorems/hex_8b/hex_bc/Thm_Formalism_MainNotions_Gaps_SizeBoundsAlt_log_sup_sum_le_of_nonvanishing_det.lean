-- Prove2me | Theorems.hex_8b.hex_bc.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_log_sup_sum_le_of_nonvanishing_det
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.log_sup_sum_le_of_nonvanishing_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:53.771119+00:00
-- url     : https://prove2.me/theorems/8bbc12d9-d7fe-555f-9b5e-bae3a175fe2a
-- title:
--   Size Bounds Alt: log sup sum le of nonvanishing det
-- statement:
--   The Size Bounds Alt construction uses the log sup sum le of nonvanishing det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L687-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L687-L737

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.log_sup_sum_le_of_nonvanishing_det (M : Submodule (𝓞 K) V) {ρ : ℕ} (z : Fin ρ → (ι →₀ ℕ) →₀ V)
    (c : HeightOneSpectrum (𝓞 K) → ℝ) (hc0 : ∀ la, 0 ≤ c la) (hG : GaussLe M z c)
    (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0)
    {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) (Ctr : ℝ) (hCtr : 0 < Ctr) (hT : Trans M Hm Ctr)
    (sup : (K →+* ℂ) → V → ℝ) (hsup : ∀ σ f, f ≠ 0 → 0 < sup σ f) (A0 Pd : ℝ)
    (hLAM : ∀ f ∈ M, f ≠ 0 → -A0 ≤ (∑ σ : K →+* ℂ, Real.log (sup σ f)) / (Fintype.card (K →+* ℂ) : ℝ))
    (hS2 : ∀ σ f, sup σ f ^ 2 ≤ Real.exp Pd * N2 σ f ^ 2)
    (a0 lrw : ℝ) (mx : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → Fin ρ → ℝ)
    (hE : ∀ σ k, ∑ γ ∈ (z k).support, N2 σ (z k γ) ≤ Real.exp (a0 * (lrw + mx σ) + S σ k))
    (LamW Lam0 : ℝ) (ha0 : 0 ≤ a0)
    (hLW : (∑ σ, mx σ) / (Fintype.card (K →+* ℂ) : ℝ) ≤ LamW)
    (hL0 : ∀ k, (∑ σ, S σ k) / (Fintype.card (K →+* ℂ) : ℝ) ≤ Lam0) :
    Summable (fun la => c la * lnN la) ∧
      ∑' la, c la * lnN la ≤ ρ * ((finrank ℚ K : ℝ) * (a0 * (LamW + lrw) + Lam0 + (A0 + Pd / 2) +
        (Real.log Ctr - Real.log (finrank ℚ K : ℝ) / 2)) + Real.log |((discr K : ℤ) : ℝ)|) := by sorry
