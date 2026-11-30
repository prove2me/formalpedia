-- Prove2me | Theorems.hex_8a.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_pol_der
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.pol_der
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:57:47.37253+00:00
-- url     : https://prove2.me/theorems/8acab55b-19d0-586b-8c58-b6c82797bd5d
-- title:
--   Tay: pol der
-- statement:
--   The Tay construction uses the pol der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L257-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L257-L264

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.pol_der (p : σ) : der R (pol σ R) (pol_isTay σ R) (pol_isCst σ R) p = MvPolynomial.pderiv p := by sorry
