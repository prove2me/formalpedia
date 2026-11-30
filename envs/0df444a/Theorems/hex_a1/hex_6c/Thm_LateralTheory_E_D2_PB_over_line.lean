-- Prove2me | Theorems.hex_a1.hex_6c.Thm_LateralTheory_E_D2_PB_over_line
-- name    : LateralTheory.E.D2.PB.over_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:03.241371+00:00
-- url     : https://prove2.me/theorems/a16c7187-ec84-55d0-a4dd-8f3fc373592d
-- title:
--   PB: over line
-- statement:
--   The PB construction uses the over line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatPf.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatPf.lean#L19-L21

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_94.hex_37.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2

theorem LateralTheory.E.D2.PB.over_line {E E' : Spc} (f : E ⟶ E') {N : ℕ} (V : E' ⟶ ofCat (glCat N)) :
    PB.over f V ≫ PB.line V = PB.line (f ≫ V) := by sorry
