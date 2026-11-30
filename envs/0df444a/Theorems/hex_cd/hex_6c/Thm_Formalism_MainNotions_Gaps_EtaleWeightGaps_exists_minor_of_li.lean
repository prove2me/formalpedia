-- Prove2me | Theorems.hex_cd.hex_6c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_minor_of_li
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_minor_of_li
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:54.479756+00:00
-- url     : https://prove2.me/theorems/cd6c6686-775e-554e-8185-321122b0d767
-- title:
--   Etale Weight Gaps: exists minor of li
-- statement:
--   The Etale Weight Gaps construction uses the exists minor of li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L13-L37

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_minor_of_li {F : Type} [Field F] {ρ d : ℕ} (u : Fin ρ → Fin d → F) (hu : LinearIndependent F u) :
    ∃ J : Fin ρ → Fin d, (Matrix.of fun i k => u k (J i)).det ≠ 0 := by sorry
