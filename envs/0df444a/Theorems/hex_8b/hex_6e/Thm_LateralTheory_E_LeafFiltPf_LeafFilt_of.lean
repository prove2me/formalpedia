-- Prove2me | Theorems.hex_8b.hex_6e.Thm_LateralTheory_E_LeafFiltPf_LeafFilt_of
-- name    : LateralTheory.E.LeafFiltPf.LeafFilt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:54:59.438036+00:00
-- url     : https://prove2.me/theorems/8b6e9c85-8791-5116-9266-c66418d734c4
-- title:
--   Leaf Filt Pf: Leaf Filt of
-- statement:
--   The Leaf Filt Pf construction uses the Leaf Filt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L123-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L123-L154

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_2f.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafFiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafFiltPf
variable {R : Type} [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ)

theorem LateralTheory.E.LeafFiltPf.LeafFilt_of : LateralTheory.E.LeafSSCut.LeafFilt := by sorry
