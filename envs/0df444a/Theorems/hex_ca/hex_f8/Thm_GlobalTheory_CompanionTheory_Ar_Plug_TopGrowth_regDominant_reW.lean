-- Prove2me | Theorems.hex_ca.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TopGrowth_regDominant_reW
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.TopGrowth.regDominant_reW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:37:36.639693+00:00
-- url     : https://prove2.me/theorems/caf8bbc3-652c-562b-8514-a699c610ac14
-- title:
--   Top Growth: reg Dominant re W
-- statement:
--   The Top Growth construction uses the reg Dominant re W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormDegreeBound.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformNormDegreeBound.lean#L89-L91

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightCountStatement
import Definitions.hex_49.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightEstimateStatement
import Definitions.hex_ff.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompatStatement
import Definitions.hex_b8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSectionsCuspLawsStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_be.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormDegreeBound
import Theorems.hex_1a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Plug_regDominant_reW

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.TopGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}

theorem GlobalTheory.CompanionTheory.Ar.Plug.TopGrowth.regDominant_reW [DecidableEq (CMType H)] {u : GlobalTheory.AllWt.Weight Dw} (hu : ∀ τ, StrictAnti (u τ)) :
    Top.RegDominant (reW u) := by sorry
