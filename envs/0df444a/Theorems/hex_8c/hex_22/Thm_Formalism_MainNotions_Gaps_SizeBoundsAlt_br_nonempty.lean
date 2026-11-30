-- Prove2me | Theorems.hex_8c.hex_22.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_br_nonempty
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.br_nonempty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:03:46.567138+00:00
-- url     : https://prove2.me/theorems/8c220ae8-de86-51bd-987f-9ff91acadf47
-- title:
--   Size Bounds Alt: br nonempty
-- statement:
--   The Size Bounds Alt construction uses the br nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1960-L1976
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1960-L1976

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
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.br_nonempty {M : Submodule (𝓞 K) V} (hfgM : M.FG) {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V}
    (hz : ∀ k β, z k β ∈ M) (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0) (la : HeightOneSpectrum (𝓞 K)) :
    ∃ (φ : Fin ρ → V →ₗ[K] K) (β : ι →₀ ℕ), (∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) ∧
      (detPoly φ z).coeff β ≠ 0 ∧ vAdd la ((detPoly φ z).coeff β) = (gaussC M z la : ℤ) := by sorry
