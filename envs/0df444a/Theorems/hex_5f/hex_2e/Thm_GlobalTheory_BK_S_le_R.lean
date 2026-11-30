-- Prove2me | Theorems.hex_5f.hex_2e.Thm_GlobalTheory_BK_S_le_R
-- name    : GlobalTheory.BK.S_le_R
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:58:10.84769+00:00
-- url     : https://prove2.me/theorems/5f2e2979-fb9c-4c46-8e04-2109ae5aaf9e
-- title:
--   BK: S le R
-- statement:
--   The BK construction uses the S le R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormPowLeNormFactorial.lean#L522-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormPowLeNormFactorial.lean#L522-L528

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
include l

theorem GlobalTheory.BK.S_le_R (e : ℕ) [NeZero e] : S O K e ≤ R O K l (1 / e) := by sorry
