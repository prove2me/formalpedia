-- Prove2me | Theorems.hex_90.hex_7e.Thm_GlobalTheory_LocM_ospan_eq_span
-- name    : GlobalTheory.LocM.ospan_eq_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:53:28.717426+00:00
-- url     : https://prove2.me/theorems/907ec40e-0730-5892-9ae0-c3a6b8b362f0
-- title:
--   Loc M: ospan eq span
-- statement:
--   The Loc M construction uses the ospan eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PairVEqZeroOfMemLieSpan.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PairVEqZeroOfMemLieSpan.lean#L16-L27

import Mathlib
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackAbVarModel
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.ShFam Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM

theorem GlobalTheory.LocM.ospan_eq_span {C V : Type} [NormedField C] [IsUltrametricDist C] [AddCommGroup V] [Module C V]
    [Module ↥(intO C) V] [IsScalarTower ↥(intO C) C V] (s : Set V) :
    Ospan (C := C) s = (Submodule.span ↥(intO C) s).toAddSubgroup := by sorry
