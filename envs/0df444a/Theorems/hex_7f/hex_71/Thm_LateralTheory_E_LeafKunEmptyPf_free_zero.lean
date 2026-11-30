-- Prove2me | Theorems.hex_7f.hex_71.Thm_LateralTheory_E_LeafKunEmptyPf_free_zero
-- name    : LateralTheory.E.LeafKunEmptyPf.free_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:50:02.546219+00:00
-- url     : https://prove2.me/theorems/7f715366-0eb9-5092-92eb-55153f3593ff
-- title:
--   Leaf Kun Empty Pf: free zero
-- statement:
--   The Leaf Kun Empty Pf construction uses the free zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunEmptyPf.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunEmptyPf.lean#L27-L33

import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunEmptyPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafKunEmptyPf.free_zero (Z : Scheme.{0}) [IsEmpty Z] : IsZero ((free R).obj (yoneda.obj Z)) := by sorry
