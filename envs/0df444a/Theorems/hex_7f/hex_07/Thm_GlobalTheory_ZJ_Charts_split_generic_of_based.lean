-- Prove2me | Theorems.hex_7f.hex_07.Thm_GlobalTheory_ZJ_Charts_split_generic_of_based
-- name    : GlobalTheory.ZJ.Charts.split_generic_of_based
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:37:10.156977+00:00
-- url     : https://prove2.me/theorems/7f07ad3a-af84-511c-b9c9-0777509d2afa
-- title:
--   Charts: split generic of based
-- statement:
--   The Charts construction uses the split generic of based property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SplitGenericOfBasedWeightedCharts.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SplitGenericOfBasedWeightedCharts.lean#L18-L24

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibreStatement
import Definitions.hex_a4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorusStatement
import Definitions.hex_19.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibreStatement
import Definitions.hex_3f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatiosStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedBasePointFreeGenericFibreStatement
import Definitions.hex_93.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitGenericOfBasedWeightedCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ

theorem GlobalTheory.ZJ.Charts.split_generic_of_based : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (C : Charts G.left) (d : ℕ) (c : Fin d → C.Cl) (Sg : Set (Sp R)) [IsAffineHom (pullback.fst G.hom (Out.jK R))], Dense Sg → C.SplitOn c Sg → ∀ (a) (j : Fin d → C.I), C.Based c a j → Charts.Split (H := ((Over.pullback (Out.jK R)).obj G)) (C.pull (pullback.fst G.hom (Out.jK R))) c := by sorry
