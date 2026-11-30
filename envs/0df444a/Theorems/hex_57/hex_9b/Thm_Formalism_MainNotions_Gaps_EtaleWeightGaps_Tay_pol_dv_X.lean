-- Prove2me | Theorems.hex_57.hex_9b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_pol_dv_X
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.pol_dv_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:57:46.349292+00:00
-- url     : https://prove2.me/theorems/579b14ac-137f-591b-bff2-c79d5f6c3d2a
-- title:
--   Tay: pol dv X
-- statement:
--   The Tay construction uses the pol dv X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L218-L223

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]
variable (σ) (R : Type*) [CommRing R]

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.pol_dv_X [DecidableEq σ] (p q : σ) : dv (pol σ R) p (MvPolynomial.X q) = if p = q then 1 else 0 := by sorry
