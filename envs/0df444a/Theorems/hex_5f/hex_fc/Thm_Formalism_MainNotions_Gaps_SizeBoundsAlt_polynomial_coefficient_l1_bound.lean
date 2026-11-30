-- Prove2me | Theorems.hex_5f.hex_fc.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_polynomial_coefficient_l1_bound
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.polynomial_coefficient_l1_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:36.171432+00:00
-- url     : https://prove2.me/theorems/5ffc1972-f118-5633-91f2-92fc51bf33e2
-- title:
--   Size Bounds Alt: polynomial coefficient l1 bound
-- statement:
--   The Size Bounds Alt construction uses the polynomial coefficient l1 bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1558-L1577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1558-L1577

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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.polynomial_coefficient_l1_bound (X : PJ D B P j) (hSM : SubMul X) {wL w0 : WeightFamilies.Wt D j} {N : ℕ} (w : Fin N → B.Cusp j wL)
    (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j w0) (σ : B.KO →+* ℂ)
    (z : ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j (wtIter wadd wL w0 (∑ i, al i)))
    (hz : ∀ β, X.inc _ (z β) = (zPoly X w al θ).coeff β) :
    ∑ γ ∈ z.support, B.supN j _ σ (z γ) ≤ (∑ k, B.supN j wL σ (w k)) ^ (∑ i, al i) * B.supN j w0 σ θ := by sorry
