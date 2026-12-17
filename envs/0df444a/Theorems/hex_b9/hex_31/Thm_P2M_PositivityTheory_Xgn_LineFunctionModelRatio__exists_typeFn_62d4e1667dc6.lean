-- Prove2me | Theorems.hex_b9.hex_31.Thm_P2M_PositivityTheory_Xgn_LineFunctionModelRatio__exists_typeFn_62d4e1667dc6
-- name    : P2M_PositivityTheory_Xgn_LineFunctionModelRatio__exists_typeFn_62d4e1667dc6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:12:25.586298+00:00
-- url     : https://prove2.me/theorems/b9316e48-8fd4-5920-97b5-25a5ec3c2172
-- title:
--   P2 M Positivity Theory Xgn Line Function Model Ratio  exists type Fn 62d4e1667dc6: P2 M Positivity Theory Xgn Line Function Model Ratio  exists type Fn 62d4e1667dc6
-- statement:
--   The P2 M Positivity Theory Xgn Line Function Model Ratio  exists type Fn 62d4e1667dc6 construction uses the P2 M Positivity Theory Xgn Line Function Model Ratio  exists type Fn 62d4e1667dc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LineFunctionModelRatio.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LineFunctionModelRatio.lean#L18-L32

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_57.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionAnalyticNorm
import Definitions.hex_ac.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitAnalyticFunction
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexUniformisationHolds
import Definitions.hex_b7.hex_e3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FrameRatioConstantRational
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LineFunctionModelRatio
import Theorems.hex_c2.hex_30.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticBasisLevel_exists_typeFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LineFunctionModelRatio₂

theorem P2M_PositivityTheory_Xgn_LineFunctionModelRatio__exists_typeFn_62d4e1667dc6 {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (p q : ℕ) :
    ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ)), IsTypeFn H p q ty := by sorry

alias «PositivityTheory».«Xgn».«LineFunctionModelRatio₂».«exists_typeFn» := P2M_PositivityTheory_Xgn_LineFunctionModelRatio__exists_typeFn_62d4e1667dc6
