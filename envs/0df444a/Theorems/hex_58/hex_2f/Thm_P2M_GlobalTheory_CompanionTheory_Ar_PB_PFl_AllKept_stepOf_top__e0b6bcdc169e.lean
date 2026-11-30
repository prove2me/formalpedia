-- Prove2me | Theorems.hex_58.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_top__e0b6bcdc169e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_top__e0b6bcdc169e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:36.772161+00:00
-- url     : https://prove2.me/theorems/582fbd7e-7ad3-43d6-9d55-2dd4ed95d0ca
-- title:
--   P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of top  e0b6bcdc169e: P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of top  e0b6bcdc169e
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of top  e0b6bcdc169e construction uses the P2 M Global Theory Companion Theory Ar PB PFl All Kept step Of top  e0b6bcdc169e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CardPIdxEqChoose.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CardPIdxEqChoose.lean#L24-L30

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_top__e0b6bcdc169e (hj : j ≤ N) (c d : Fin N) (hd : d ∈ stepCols N j (stepOf N j c)) : d ≤ c := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«PFl».«AllKept».«stepOf_top'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_PFl_AllKept_stepOf_top__e0b6bcdc169e
