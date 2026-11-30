-- Prove2me | Theorems.hex_cb.hex_33.Thm_P2M_Formalism_MainNotions_BridgeLemma__card_class_reps_plane_le_da1d1fff534a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__card_class_reps_plane_le_da1d1fff534a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:00:56.47715+00:00
-- url     : https://prove2.me/theorems/cb33c7bd-1930-580a-b377-c13460a295b3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  card class reps plane le da1d1fff534a: P2 M Formalism Main Notions Bridge Lemma  card class reps plane le da1d1fff534a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  card class reps plane le da1d1fff534a construction uses the P2 M Formalism Main Notions Bridge Lemma  card class reps plane le da1d1fff534a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PlaneMassBoundOfFacts.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PlaneMassBoundOfFacts.lean#L27-L41

import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_50.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusOrthonormalIntegralUnimodular
import Definitions.hex_f9.hex_64.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MassPowLeExpRpow
import Definitions.hex_8b.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PlaneMassBoundOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.HermitianLatticesTheory

theorem P2M_Formalism_MainNotions_BridgeLemma__card_class_reps_plane_le_da1d1fff534a (K : Type) [Field K] [NumberField K] [StarRing K] (B₁ : ℝ)
    (hA : ShortVectorEveryPlace K B₁) (hB : SecondOrthogonalVector K) (hC : PlaneClassCount K) (hrd : 0 ≤ rootDiscriminant K)
    (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V) (hs : h.IsSymm) (hL : IsOrthoLattice h L 2)
    (s : Finset (Submodule (𝓞 K) V)) (hreps : Formalism.ThetaLiftIndependence.IsClassReps h L s) :
    (s.card : ℝ) ≤ (1 + 2 * B₁) ^ (2 * finrank ℚ K) * (1 + 2 * (B₁ * rootDiscriminant K)) ^ (2 * finrank ℚ K) *
      (B₁ * (B₁ * rootDiscriminant K)) ^ (4 * finrank ℚ K) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«card_class_reps_plane_le» := P2M_Formalism_MainNotions_BridgeLemma__card_class_reps_plane_le_da1d1fff534a
