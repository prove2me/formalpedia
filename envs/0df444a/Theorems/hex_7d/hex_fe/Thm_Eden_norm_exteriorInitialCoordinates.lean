-- Prove2me | Theorems.hex_7d.hex_fe.Thm_Eden_norm_exteriorInitialCoordinates
-- name    : Eden.norm_exteriorInitialCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:34:44.927808+00:00
-- url     : https://prove2.me/theorems/7dfe29bd-bc72-519d-893f-015561332ecb
-- title:
--   Eden: norm exterior Initial Coordinates
-- statement:
--   The Eden construction uses the norm exterior Initial Coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorOperatorNorm.lean#L66-L69
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorOperatorNorm.lean#L66-L69

import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
import Definitions.hex_50.hex_86.Def_Eden_SelectedProducts
import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
import Definitions.hex_b7.hex_c3.Def_Eden_ExteriorOperatorNorm
set_option autoImplicit true
noncomputable section
open Set
open Eden

theorem Eden.norm_exteriorInitialCoordinates (k : ℕ) (p : PhaseSpace) (v : ExteriorSpace k) :
    ‖exteriorInitialCoordinates k p v‖ = ‖v‖ := by sorry
