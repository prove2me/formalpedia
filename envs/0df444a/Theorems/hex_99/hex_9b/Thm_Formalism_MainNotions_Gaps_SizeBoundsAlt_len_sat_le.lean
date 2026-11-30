-- Prove2me | Theorems.hex_99.hex_9b.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_len_sat_le
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.len_sat_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:50.541835+00:00
-- url     : https://prove2.me/theorems/999b514c-c298-5ef7-bcad-9dbdcd907e5c
-- title:
--   Size Bounds Alt: len sat le
-- statement:
--   The Size Bounds Alt construction uses the len sat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1794-L1931
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1794-L1931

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.len_sat_le {R F : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Algebra R F]
    [IsFractionRing R F] {V1 : Type} [AddCommGroup V1] [Module F V1] [Module R V1] [IsScalarTower R F V1]
    (M1 : Submodule R V1) (hfg : M1.FG) {ρ : ℕ} (z : Fin ρ → V1) (hz : ∀ k, z k ∈ M1)
    (hli : LinearIndependent F z) (Z : Submodule R V1) (hZ1 : Submodule.span R (Set.range z) ≤ Z)
    (φ : Fin ρ → V1 →ₗ[F] F) (hφ : ∀ i, ∀ f ∈ M1, φ i f ∈ Set.range (algebraMap R F)) (r : R)
    (hr : algebraMap R F r = (Matrix.of fun i k => φ i (z k)).det) :
    Module.length R (↥(M1 ⊓ (Submodule.span F (Set.range z)).restrictScalars R) ⧸
      Z.comap (M1 ⊓ (Submodule.span F (Set.range z)).restrictScalars R).subtype) ≤
      IsDiscreteValuationRing.addVal R r := by sorry
