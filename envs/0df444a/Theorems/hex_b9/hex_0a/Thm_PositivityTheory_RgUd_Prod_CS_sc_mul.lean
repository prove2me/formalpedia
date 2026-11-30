-- Prove2me | Theorems.hex_b9.hex_0a.Thm_PositivityTheory_RgUd_Prod_CS_sc_mul
-- name    : PositivityTheory.RgUd.Prod.CS.sc_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:44:01.759465+00:00
-- url     : https://prove2.me/theorems/b90a7822-b694-5a2d-8639-bc024bec51bd
-- title:
--   CS: sc mul
-- statement:
--   The CS construction uses the sc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/CentralGenerators/CentralSubGen.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/CentralGenerators/CentralSubGen.lean#L13-L13

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_90.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralGenerators_CentralSubGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.CS
variable {k : Type} [Field k]

theorem PositivityTheory.RgUd.Prod.CS.sc_mul (n : ℕ) (y z : kˣ) : sc n (y * z) = sc n y * sc n z := by sorry
