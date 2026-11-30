-- Prove2me | Theorems.hex_7d.hex_36.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gc_coeff_int
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.gc_coeff_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:24.461573+00:00
-- url     : https://prove2.me/theorems/7d361499-94bb-57eb-9914-bfb7f2b3b38d
-- title:
--   Size Bounds Alt: gc coeff int
-- statement:
--   The Size Bounds Alt construction uses the gc coeff int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L655-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L655-L665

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

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.gc_coeff_int {M : Submodule (𝓞 K) V} {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V} (hz : ∀ k β, z k β ∈ M)
    (la : HeightOneSpectrum (𝓞 K)) (φ : Fin ρ → V →ₗ[K] K)
    (hφ : ∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) (β : ι →₀ ℕ) :
    la.valuation K ((detPoly φ z).coeff β) ≤ 1 := by sorry
