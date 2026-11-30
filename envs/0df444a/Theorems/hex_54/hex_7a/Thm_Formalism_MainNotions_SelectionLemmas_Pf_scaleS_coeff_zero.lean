-- Prove2me | Theorems.hex_54.hex_7a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_scaleS_coeff_zero
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.scaleS_coeff_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:26.000129+00:00
-- url     : https://prove2.me/theorems/547a2d91-3e26-5edf-9fb8-64241b0ab8c6
-- title:
--   Pf: scale S coeff zero
-- statement:
--   The Pf construction uses the scale S coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L51-L61

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_5a.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ScaleSCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {R σ : Type} [CommRing R] (S : Set σ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.scaleS_coeff_zero (f : MvPolynomial σ R) : (scaleS S f).coeff 0 = kill S f := by sorry
