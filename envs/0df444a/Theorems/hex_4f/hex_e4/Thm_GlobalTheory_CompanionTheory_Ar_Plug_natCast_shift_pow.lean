-- Prove2me | Theorems.hex_4f.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Plug_natCast_shift_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.natCast_shift_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:45.906132+00:00
-- url     : https://prove2.me/theorems/4fe40255-ede1-5df4-bdad-21ccbc14ca2b
-- title:
--   Plug: nat Cast shift pow
-- statement:
--   The Plug construction uses the nat Cast shift pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CountVolumePowerComparison.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CountVolumePowerComparison.lean#L31-L40

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CountVolumePowerComparison
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug

theorem GlobalTheory.CompanionTheory.Ar.Plug.natCast_shift_pow (D j k : ℕ) (hk : 0 < k) :
    ((8 * (k + j) : ℕ) : ℝ≥0∞) ^ (D + 1) =
      ENNReal.ofReal ((1 + (j : ℝ) / k) ^ (D + 1)) * ((8 * k : ℕ) : ℝ≥0∞) ^ (D + 1) := by sorry
