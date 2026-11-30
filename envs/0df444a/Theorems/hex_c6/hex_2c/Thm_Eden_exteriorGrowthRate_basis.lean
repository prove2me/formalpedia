-- Prove2me | Theorems.hex_c6.hex_2c.Thm_Eden_exteriorGrowthRate_basis
-- name    : Eden.exteriorGrowthRate_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:33:29.701828+00:00
-- url     : https://prove2.me/theorems/c62c7c1e-813d-45da-a5b9-7d569b0e099c
-- title:
--   Eden: exterior Growth Rate basis
-- statement:
--   The Eden construction uses the exterior Growth Rate basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorMaximalGrowth.lean#L76-L79
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorMaximalGrowth.lean#L76-L79

import Definitions.hex_59.hex_1e.Def_Eden_ExteriorLimits
import Definitions.hex_63.hex_92.Def_Eden_SelectedSums
import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Mathlib.Topology.Order.LiminfLimsup
import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
set_option autoImplicit true
noncomputable section
open Filter Set
open scoped Topology
open Eden

theorem Eden.exteriorGrowthRate_basis (k : ℕ) (c : ℝ) (p : PhaseSpace) (s : ExteriorIndex k) :
    exteriorGrowthRate k c p (initialExteriorBasisVector k p s) = exteriorRate k c p s := by sorry
