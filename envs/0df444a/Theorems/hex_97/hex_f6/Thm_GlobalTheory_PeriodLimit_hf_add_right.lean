-- Prove2me | Theorems.hex_97.hex_f6.Thm_GlobalTheory_PeriodLimit_hf_add_right
-- name    : GlobalTheory.PeriodLimit.hf_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:36:24.295975+00:00
-- url     : https://prove2.me/theorems/97f6107c-e5b6-5158-bda8-dc366b6cbe0a
-- title:
--   Period Limit: hf add right
-- statement:
--   The Period Limit construction uses the hf add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L26-L28

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartUniformConstantsHalfPolydisc
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound
import Theorems.hex_5d.hex_61.Thm_GlobalTheory_UTrans_Calc_hf_add_right
import Theorems.hex_52.hex_63.Thm_GlobalTheory_UTrans_PlaneRefl_hf_add_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.PeriodLimit

theorem GlobalTheory.PeriodLimit.hf_add_right {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (u w w' : Fin g → ℂ) :
    hermForm H u (w + w') = hermForm H u w + hermForm H u w' := by sorry
