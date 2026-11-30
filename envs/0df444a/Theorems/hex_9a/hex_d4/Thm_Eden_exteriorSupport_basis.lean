-- Prove2me | Theorems.hex_9a.hex_d4.Thm_Eden_exteriorSupport_basis
-- name    : Eden.exteriorSupport_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:34:00.11086+00:00
-- url     : https://prove2.me/theorems/9ad4c986-56ca-5095-bd9a-81e98af24996
-- title:
--   Eden: exterior Support basis
-- statement:
--   The Eden construction uses the exterior Support basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorMaximalGrowth.lean#L70-L74
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExteriorMaximalGrowth.lean#L70-L74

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

theorem Eden.exteriorSupport_basis (k : ℕ) (p : PhaseSpace) (s : ExteriorIndex k) :
    exteriorSupport k p (initialExteriorBasisVector k p s) = {s} := by sorry
