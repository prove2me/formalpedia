-- Prove2me | Theorems.hex_8f.hex_c0.Thm_PositivityTheory_Sph_M2_ZC_mem_A
-- name    : PositivityTheory.Sph.M2.ZC.mem_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:14:33.072647+00:00
-- url     : https://prove2.me/theorems/8fc03dd6-a0b1-516d-a744-31e7f3a8e7ad
-- title:
--   ZC: mem A
-- statement:
--   The ZC construction uses the mem A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L33-L33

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

theorem PositivityTheory.Sph.M2.ZC.mem_A {r y : L} : y ∈ A r ↔ r * y ∈ intL L := by sorry
