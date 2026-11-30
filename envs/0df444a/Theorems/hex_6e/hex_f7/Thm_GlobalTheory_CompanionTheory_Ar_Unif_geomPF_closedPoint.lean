-- Prove2me | Theorems.hex_6e.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Unif_geomPF_closedPoint
-- name    : GlobalTheory.CompanionTheory.Ar.Unif.geomPF_closedPoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:17:54.906222+00:00
-- url     : https://prove2.me/theorems/6ef78aac-d6f2-517e-a28f-f2880598f34f
-- title:
--   Unif: geom PF closed Point
-- statement:
--   The Unif construction uses the geom PF closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PelUniformisedGeometricFree.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PelUniformisedGeometricFree.lean#L11-L12

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_81.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CgUnif
import Definitions.hex_93.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Unif

theorem GlobalTheory.CompanionTheory.Ar.Unif.geomPF_closedPoint : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (t : SAB H (Sp R)) (_ : PELUnif (IsLocalRing.maximalIdeal R) t), GeomPF t (spMap (IsLocalRing.residue R)) := by sorry
