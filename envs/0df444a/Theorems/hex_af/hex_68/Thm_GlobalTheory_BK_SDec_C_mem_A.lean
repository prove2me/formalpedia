-- Prove2me | Theorems.hex_af.hex_68.Thm_GlobalTheory_BK_SDec_C_mem_A
-- name    : GlobalTheory.BK.SDec.C_mem_A
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:17:12.812749+00:00
-- url     : https://prove2.me/theorems/af6873cf-e949-5fd0-a82d-07e115523365
-- title:
--   SDec: C mem A
-- statement:
--   The SDec construction uses the C mem A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingEqIntegralAddEisensteinFiltration.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingEqIntegralAddEisensteinFiltration.lean#L68-L69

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
omit [Fact l.Prime] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.BK.SDec.C_mem_A {c : K} (hc : ‖c‖ ≤ 1) : C c ∈ A O K := by sorry
