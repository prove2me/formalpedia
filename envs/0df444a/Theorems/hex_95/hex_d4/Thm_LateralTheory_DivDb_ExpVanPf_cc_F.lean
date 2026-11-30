-- Prove2me | Theorems.hex_95.hex_d4.Thm_LateralTheory_DivDb_ExpVanPf_cc_F
-- name    : LateralTheory.DivDb.ExpVanPf.cc_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:32.270381+00:00
-- url     : https://prove2.me/theorems/95d42f73-86a6-5a21-a0a5-cd83c4f3f5f2
-- title:
--   Exp Van Pf: cc F
-- statement:
--   The Exp Van Pf construction uses the cc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L29-L36

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ExpVanPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C] {N : ℕ}
omit [CharZero C]

theorem LateralTheory.DivDb.ExpVanPf.cc_F (Y : Mat C N) (f : MP C N) : PowerSeries.constantCoeff (F Y f) = ev 1 f := by sorry
