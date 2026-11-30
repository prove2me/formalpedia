-- Prove2me | Theorems.hex_4e.hex_a6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frMap_eq_zero_iff
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.frMap_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:23.495023+00:00
-- url     : https://prove2.me/theorems/4ea65803-19a4-5f79-a03a-fa285c0c2d45
-- title:
--   Etale Weight Gaps: fr Map eq zero iff
-- statement:
--   The Etale Weight Gaps construction uses the fr Map eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L36-L44

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (s : R)
variable (L : Type*) [CommRing L] [Algebra R L] [IsLocalization.Away s L] [Algebra K L] [IsScalarTower K R L]

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.frMap_eq_zero_iff (k : ℕ) (g : R) : frMap (K := K) s L k g = 0 ↔ ∃ m : ℕ, s ^ m * g = 0 := by sorry
