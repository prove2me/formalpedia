-- Prove2me | Theorems.hex_8c.hex_fe.Thm_Formalism_MainNotions_SelectionLemmas_Pf_map_mem_restrictSupport
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.map_mem_restrictSupport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:29.760247+00:00
-- url     : https://prove2.me/theorems/8cfea2b4-81be-4f94-8a7f-6df734cc94e4
-- title:
--   Pf: map mem restrict Support
-- statement:
--   The Pf construction uses the map mem restrict Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean#L122-L126

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.map_mem_restrictSupport {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ : Type} (s : Set (σ →₀ ℕ))
    {P : MvPolynomial σ R} (hP : P ∈ restrictSupport R s) : MvPolynomial.map f P ∈ restrictSupport S s := by sorry
