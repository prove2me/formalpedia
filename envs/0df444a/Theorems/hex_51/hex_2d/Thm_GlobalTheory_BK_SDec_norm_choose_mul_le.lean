-- Prove2me | Theorems.hex_51.hex_2d.Thm_GlobalTheory_BK_SDec_norm_choose_mul_le
-- name    : GlobalTheory.BK.SDec.norm_choose_mul_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:02.987804+00:00
-- url     : https://prove2.me/theorems/512de169-57f6-57d3-ab6c-1c1a2be084db
-- title:
--   SDec: norm choose mul le
-- statement:
--   The SDec construction uses the norm choose mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingEqIntegralAddEisensteinFiltration.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingEqIntegralAddEisensteinFiltration.lean#L20-L28

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SDec
open Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
omit [IsUltrametricDist K]

theorem GlobalTheory.BK.SDec.norm_choose_mul_le (q k : ℕ) :
    ‖((q.choose k : K) * (k.factorial : K) * (-(l : K)) ^ (q - k))‖ ≤ ‖(q.factorial : K)‖ := by sorry
