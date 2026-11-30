-- Prove2me | Theorems.hex_8c.hex_17.Thm_Formalism_MainNotions_SelectionLemmas_Pf_expand_pow_of_map
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.expand_pow_of_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:43:56.190451+00:00
-- url     : https://prove2.me/theorems/8c172b0f-ec5e-5365-b35a-86c10b92e5f6
-- title:
--   Pf: expand pow of map
-- statement:
--   The Pf construction uses the expand pow of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrobeniusReductionProduct.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrobeniusReductionProduct.lean#L25-L28

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.expand_pow_of_map (p : ℕ) [Fact p.Prime] {Fd : Type} [Field Fd] (φ : ZMod p →+* Fd) {σ : Type}
    (f : MvPolynomial σ (ZMod p)) (n : ℕ) :
    expand (p ^ n) (MvPolynomial.map φ f) = (MvPolynomial.map φ f) ^ (p ^ n) := by sorry
