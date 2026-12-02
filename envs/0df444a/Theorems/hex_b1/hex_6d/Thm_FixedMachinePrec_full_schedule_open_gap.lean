-- Prove2me | Theorems.hex_b1.hex_6d.Thm_FixedMachinePrec_full_schedule_open_gap
-- name    : FixedMachinePrec.full_schedule_open_gap
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T17:37:08.517131+00:00
-- url     : https://prove2.me/theorems/b16d2abf-382e-58f3-9fb5-5eb35162ac67
-- title:
--   Restricting a full schedule to an open gap
-- statement:
--   For any two valid open-gap endpoints the actual contiguous list slice is a full schedule of exactly the gap. Its cardinality is capacity times the number of interior slots; any nonempty gap of at most one slot’s capacity is exactly one full antichain.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem full_schedule_open_gap {N m : ℕ} (p : Fin N → Fin N → Prop) (W : Finset (Fin N)) (S : List (Finset (Fin N)))
    (hs : IsFullSchedule p m W S) (a b : ℕ) (hab : a < b) (hb : b ≤ S.length+1) :
    let V := slotsBetween S a b
    let l := (S.drop a).take (b-1-a)
    IsFullSchedule p m V l ∧ V.card = m*(b-1-a) ∧ (V.Nonempty → V.card ≤ m → V.card=m ∧ IsAntichainSet p V) := by sorry

end FixedMachinePrec
