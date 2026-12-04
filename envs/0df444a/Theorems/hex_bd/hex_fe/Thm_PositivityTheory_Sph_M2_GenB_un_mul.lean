-- Prove2me | Theorems.hex_bd.hex_fe.Thm_PositivityTheory_Sph_M2_GenB_un_mul
-- name    : PositivityTheory.Sph.M2.GenB.un_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:15:50.642781+00:00
-- url     : https://prove2.me/theorems/bdfe0296-2cce-535c-acc8-3c2724e91ece
-- title:
--   Gen B: un mul
-- statement:
--   The Gen B construction uses the un mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGL.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGL.lean#L75-L78

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_15.hex_7a.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.GenB
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}

theorem PositivityTheory.Sph.M2.GenB.un_mul (X Y : Matrix (Fin m) (Fin m) L) : un X * un Y = un (X + Y) := by sorry
