-- Prove2me | Theorems.hex_83.hex_e2.Thm_PositivityTheory_Sph_M2_ZC_c_int
-- name    : PositivityTheory.Sph.M2.ZC.c_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:13:48.369205+00:00
-- url     : https://prove2.me/theorems/83e278b5-49cd-5839-9478-374a47f68354
-- title:
--   ZC: c int
-- statement:
--   The ZC construction uses the c int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L126-L127

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {ϖ : L} {c : L →+* L} {q : ℕ}

theorem PositivityTheory.Sph.M2.ZC.c_int (h : IsUnramInv ϖ c q) {y : L} (hy : y ∈ intL L) : c y ∈ intL L := by sorry
