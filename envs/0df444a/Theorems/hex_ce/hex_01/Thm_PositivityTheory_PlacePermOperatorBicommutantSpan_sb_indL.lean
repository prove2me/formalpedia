-- Prove2me | Theorems.hex_ce.hex_01.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_indL
-- name    : PositivityTheory.PlacePermOperatorBicommutantSpan.sb_indL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:14.247413+00:00
-- url     : https://prove2.me/theorems/ce01959e-88ef-5596-9b4e-7677d4fc2f6c
-- title:
--   Place Perm Operator Bicommutant Span: sb ind L
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the sb ind L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/BoundedA.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/BoundedA.lean#L18-L34

import Definitions.hex_ec.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_Bounded
import Definitions.hex_bd.hex_b5.Def_Development_WeilBound_CoreStatements_ThetaDilations_FstarDil
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_02.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemmaStatement
import Definitions.hex_f4.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariantStatement
import Definitions.hex_5f.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariantStatement
import Definitions.hex_42.hex_dc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_QuadraticLevelSetDensityStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
import Definitions.hex_61.hex_79.Def_Development_WeilBound_CoreStatements_ThetaDilations_BoundedA
import Theorems.hex_62.hex_5c.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_sb_indL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan

theorem PositivityTheory.PlacePermOperatorBicommutantSpan.sb_indL {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {a : ℕ} (ha : 0 < a) :
    SB (indL (F := F) (ι := ι) a) := by sorry
