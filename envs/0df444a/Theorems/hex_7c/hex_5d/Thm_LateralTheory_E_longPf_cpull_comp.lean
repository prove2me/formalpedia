-- Prove2me | Theorems.hex_7c.hex_5d.Thm_LateralTheory_E_longPf_cpull_comp
-- name    : LateralTheory.E.longPf.cpull_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:29.874874+00:00
-- url     : https://prove2.me/theorems/7c5d8b00-30f2-5fc4-b3c4-013354487eba
-- title:
--   long Pf: cpull comp
-- statement:
--   The long Pf construction uses the cpull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPf.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPf.lean#L44-L50

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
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
open LateralTheory LateralTheory.E LateralTheory.E.longPf
open LateralTheory.E.CxDescPf

theorem LateralTheory.E.longPf.cpull_comp {R : Type} [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (I : Cx R) (n : ℤ) (x) :
    cpull (f ≫ g) I n x = cpull f I n (cpull g I n x) := by sorry
