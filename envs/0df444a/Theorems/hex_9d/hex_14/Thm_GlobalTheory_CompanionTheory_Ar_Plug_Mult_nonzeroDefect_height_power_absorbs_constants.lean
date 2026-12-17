-- Prove2me | Theorems.hex_9d.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_nonzeroDefect_height_power_absorbs_constants
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.Mult.nonzeroDefect_height_power_absorbs_constants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:03.571305+00:00
-- url     : https://prove2.me/theorems/9d1467bd-8c6c-50c2-a016-b667223abb9b
-- title:
--   Mult: nonzero Defect height power absorbs constants
-- statement:
--   The Mult construction uses the nonzero Defect height power absorbs constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L92-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L92-L119

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_ac.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValueStatement
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBound
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Mult
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Plug.Mult.nonzeroDefect_height_power_absorbs_constants {X Hh S t d W : ℝ} {τ q : ℕ} (hX : 0 ≤ X) (hH : 0 < Hh) (hS : 0 < S)
    (hb : X ≠ 0 → X ^ 8 * Hh ≤ Real.exp (q * d) * S ^ q)
    (hW : W ≤ X ^ (8 * τ) * (Real.exp (q * t) * Hh) ^ τ) :
    W ≤ Real.exp (((τ * q : ℕ) : ℝ) * (t + d)) * S ^ (τ * q) := by sorry
