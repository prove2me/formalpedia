-- Prove2me | Theorems.hex_ca.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_mem__2d9646fc2ade
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_mem__2d9646fc2ade
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:12.853638+00:00
-- url     : https://prove2.me/theorems/ca34be10-f90a-544d-ba67-50bd49e03744
-- title:
--   P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of mem  2d9646fc2ade: P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of mem  2d9646fc2ade
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of mem  2d9646fc2ade construction uses the P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of mem  2d9646fc2ade property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CardPIdxEqChoose.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CardPIdxEqChoose.lean#L18-L22

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_9b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDimensionIndexEquiv
import Definitions.hex_d2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CardPIdxEqChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.AllKept
variable {Ψ : Type} {N j : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_mem__2d9646fc2ade (hj : j ≤ N) (c : Fin N) : c ∈ stepCols N j (stepOf N j c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«PFl».«AllKept».«stepOf_mem'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_mem__2d9646fc2ade
