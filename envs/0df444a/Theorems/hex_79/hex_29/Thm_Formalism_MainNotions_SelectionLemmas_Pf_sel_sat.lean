-- Prove2me | Theorems.hex_79.hex_29.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_sat
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sel_sat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:54.497995+00:00
-- url     : https://prove2.me/theorems/79292e6c-2577-50a3-9043-cad29ca1c955
-- title:
--   Pf: sel sat
-- statement:
--   The Pf construction uses the sel sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean#L86-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean#L86-L102

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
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
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sel_sat {ι : Type} [Fintype ι] (v : ι → MvPolynomial σ O)
    (hv : LinearIndependent (FF O) fun i => MvPolynomial.map (IsLocalRing.residue O) (v i))
    (a : O) (x : MvPolynomial σ O) (ha : a ≠ 0) (h : a • x ∈ Submodule.span O (Set.range v)) :
    x ∈ Submodule.span O (Set.range v) := by sorry
