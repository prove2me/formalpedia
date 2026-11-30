-- Prove2me | Theorems.hex_51.hex_bf.Thm_Formalism_MainNotions_SelectionLemmas_Pf_ph_detPl_ne_zero
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.ph_detPl_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:44:59.565746+00:00
-- url     : https://prove2.me/theorems/51bf4355-9adf-5516-b2ca-146bb1a085e4
-- title:
--   Pf: ph det Pl ne zero
-- statement:
--   The Pf construction uses the ph det Pl ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroOfInjectiveTops.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroOfInjectiveTops.lean#L18-L49

import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Definitions.hex_af.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroOfInjectiveTops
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Classical

theorem Formalism.MainNotions.SelectionLemmas.Pf.ph_detPl_ne_zero {R : Type} [CommRing R] [Nontrivial R] {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
    (hp : 0 < p) (j x : ℤ) (hinj : Function.Injective fun a : Fin r => posOf n' (X.row j x a)) :
    phSeg R K p X.F j (plEmb R r K (X.detPl R j x)) ≠ 0 := by sorry
