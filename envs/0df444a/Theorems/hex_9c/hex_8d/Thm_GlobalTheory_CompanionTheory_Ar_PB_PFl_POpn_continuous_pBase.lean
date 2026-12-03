-- Prove2me | Theorems.hex_9c.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_POpn_continuous_pBase
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PFl.POpn.continuous_pBase
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:30.705147+00:00
-- url     : https://prove2.me/theorems/9c8dd23a-6d98-5174-b63e-610e67819a15
-- title:
--   POpn: continuous p Base
-- statement:
--   The POpn construction uses the continuous p Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalDegreeBound.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalDegreeBound.lean#L32-L34

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_c4.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionStatement
import Definitions.hex_60.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSixth
import Definitions.hex_6a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeBound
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.POpn
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.PFl.POpn.continuous_pBase (M : FlagModel y Ψ N j) (v : (Σ k, ιk k) → (Σ k, ι k)) : Continuous (pBase M v) := by sorry
