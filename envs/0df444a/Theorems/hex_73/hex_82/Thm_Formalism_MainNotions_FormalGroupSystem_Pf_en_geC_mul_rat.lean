-- Prove2me | Theorems.hex_73.hex_82.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_geC_mul_rat
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.en_geC_mul_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:43.761817+00:00
-- url     : https://prove2.me/theorems/7382bfbb-f94d-50be-93e0-eb3a4f27c163
-- title:
--   Pf: en ge C mul rat
-- statement:
--   The Pf construction uses the en ge C mul rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnGePProdRat.lean#L44-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnGePProdRat.lean#L44-L84

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_bd.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_JpSubstExpand
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.en_geC_mul_rat {x y : Y.Kc} (q1 q2 : ℚ) (hx : Y.geC x q1) (hy : Y.geC y q2) :
    Y.geC (x * y) ((q1 + q2 : ℚ) : ℝ) := by sorry
