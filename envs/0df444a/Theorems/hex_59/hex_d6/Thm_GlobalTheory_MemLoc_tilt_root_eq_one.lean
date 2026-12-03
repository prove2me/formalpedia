-- Prove2me | Theorems.hex_59.hex_d6.Thm_GlobalTheory_MemLoc_tilt_root_eq_one
-- name    : GlobalTheory.MemLoc.tilt_root_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:03.006099+00:00
-- url     : https://prove2.me/theorems/59d61d92-9820-55a3-88a0-092261b9e24a
-- title:
--   Mem Loc: tilt root eq one
-- statement:
--   The Mem Loc construction uses the tilt root eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltGaloisActionRootOfUnityCoprime.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltGaloisActionRootOfUnityCoprime.lean#L23-L33

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_77.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltGaloisActionRootOfUnityCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.tilt_root_eq_one {c : Per.Fl l} {m : ℕ} (hlm : ¬ l ∣ m) (hc : c ^ m = 1)
    (h0 : PreTilt.coeff 0 c = 1) : c = 1 := by sorry
