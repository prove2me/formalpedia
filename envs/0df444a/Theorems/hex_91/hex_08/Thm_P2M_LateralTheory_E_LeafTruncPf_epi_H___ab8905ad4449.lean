-- Prove2me | Theorems.hex_91.hex_08.Thm_P2M_LateralTheory_E_LeafTruncPf_epi_H___ab8905ad4449
-- name    : P2M_LateralTheory_E_LeafTruncPf_epi_H___ab8905ad4449
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:06.600313+00:00
-- url     : https://prove2.me/theorems/910810d3-2849-5a59-a8ea-e0dbf2ab06d5
-- title:
--   P2 M Lateral Theory E Leaf Trunc Pf epi H   ab8905ad4449: P2 M Lateral Theory E Leaf Trunc Pf epi H   ab8905ad4449
-- statement:
--   The P2 M Lateral Theory E Leaf Trunc Pf epi H   ab8905ad4449 construction uses the P2 M Lateral Theory E Leaf Trunc Pf epi H   ab8905ad4449 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L19-L25

import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
import Definitions.hex_ff.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Pretriangulated Triangulated
open LateralTheory LateralTheory.E LateralTheory.E.LeafTruncPf
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

theorem P2M_LateralTheory_E_LeafTruncPf_epi_H___ab8905ad4449 (X : DerivedCategory C) (n : ℤ) :
    Epi ((DerivedCategory.homologyFunctor C n).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app X)) := by sorry

alias «LateralTheory».«E».«LeafTruncPf».«epi_H_π» := P2M_LateralTheory_E_LeafTruncPf_epi_H___ab8905ad4449
