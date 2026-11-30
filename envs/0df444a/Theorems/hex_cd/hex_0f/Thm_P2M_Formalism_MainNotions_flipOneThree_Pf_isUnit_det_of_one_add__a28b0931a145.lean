-- Prove2me | Theorems.hex_cd.hex_0f.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_isUnit_det_of_one_add__a28b0931a145
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_isUnit_det_of_one_add__a28b0931a145
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:04:01.63278+00:00
-- url     : https://prove2.me/theorems/cd0f8bc3-9253-594d-ba7a-079af941624a
-- title:
--   P2 M Formalism Main Notions flip One Three Pf is Unit det of one add  a28b0931a145: P2 M Formalism Main Notions flip One Three Pf is Unit det of one add  a28b0931a145
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf is Unit det of one add  a28b0931a145 construction uses the P2 M Formalism Main Notions flip One Three Pf is Unit det of one add  a28b0931a145 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundOfEdgeCount.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundOfEdgeCount.lean#L55-L68

import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundOfEdgeCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_isUnit_det_of_one_add__a28b0931a145 {O ι : Type*} [CommRing O] [IsLocalRing O] [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι O) (h : ∀ i l, P i l - (1 : Matrix ι ι O) i l ∈ IsLocalRing.maximalIdeal O) :
    IsUnit P.det := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«isUnit_det_of_one_add'» := P2M_Formalism_MainNotions_flipOneThree_Pf_isUnit_det_of_one_add__a28b0931a145
