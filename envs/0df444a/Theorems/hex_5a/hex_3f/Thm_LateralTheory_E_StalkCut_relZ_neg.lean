-- Prove2me | Theorems.hex_5a.hex_3f.Thm_LateralTheory_E_StalkCut_relZ_neg
-- name    : LateralTheory.E.StalkCut.relZ_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:03.129174+00:00
-- url     : https://prove2.me/theorems/5a3ff777-becb-5605-ab19-d6abc3b1116c
-- title:
--   Stalk Cut: rel Z neg
-- statement:
--   The Stalk Cut construction uses the rel Z neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkCut.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkCut.lean#L22-L28

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_b1.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_StalkCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.StalkCut

theorem LateralTheory.E.StalkCut.relZ_neg (hH : Hyp) (q : ℕ) (i n : ℤ) {A B : CommRingCat.{0}} (f : A ⟶ B) (hn : n < 0) : RelZ q i n f := by sorry
