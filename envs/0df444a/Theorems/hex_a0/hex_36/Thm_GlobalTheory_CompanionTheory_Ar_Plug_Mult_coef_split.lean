-- Prove2me | Theorems.hex_a0.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_coef_split
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.Mult.coef_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:49.541232+00:00
-- url     : https://prove2.me/theorems/a0361870-49e2-5445-b5d8-bf821f3c9aa7
-- title:
--   Mult: coef split
-- statement:
--   The Mult construction uses the coef split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L127-L135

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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
variable {Ψ : Type} [Fintype Ψ] {Nn : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Plug.Mult.coef_split (RM : Top.RootModel Ψ Nn) (lam nu : Top.Wt Ψ Nn) (s : ℝ) (j : Option (Ψ × Fin Nn)) :
    RM.coef (lam - s • nu) s j = RM.coef lam 0 j - s * RM.coef nu (-1) j := by sorry
