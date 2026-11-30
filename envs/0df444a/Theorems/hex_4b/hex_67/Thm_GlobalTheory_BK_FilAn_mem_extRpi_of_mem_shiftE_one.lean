-- Prove2me | Theorems.hex_4b.hex_67.Thm_GlobalTheory_BK_FilAn_mem_extRpi_of_mem_shiftE_one
-- name    : GlobalTheory.BK.FilAn.mem_extRpi_of_mem_shiftE_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:56.508523+00:00
-- url     : https://prove2.me/theorems/4b67807e-765e-570b-8077-962b72adfd6d
-- title:
--   Fil An: mem ext Rpi of mem shift E one
-- statement:
--   The Fil An construction uses the mem ext Rpi of mem shift E one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemAnalyticFiltrationIffLatticeFiltrationAdd.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemAnalyticFiltrationIffLatticeFiltrationAdd.lean#L42-L51

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FilAn
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι)
omit [CompleteSpace K]

theorem GlobalTheory.BK.FilAn.mem_extRpi_of_mem_shiftE_one {z : Vec K a ι} (hz : z ∈ shiftE l e 1 (P.ext (Rpi O K l e))) :
    z ∈ P.ext (Rpi O K l e) := by sorry
