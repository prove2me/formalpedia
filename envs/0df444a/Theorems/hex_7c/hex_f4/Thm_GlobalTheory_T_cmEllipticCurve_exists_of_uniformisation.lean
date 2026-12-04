-- Prove2me | Theorems.hex_7c.hex_f4.Thm_GlobalTheory_T_cmEllipticCurve_exists_of_uniformisation
-- name    : GlobalTheory.T.cmEllipticCurve_exists_of_uniformisation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:19:26.639872+00:00
-- url     : https://prove2.me/theorems/7cf41a24-af6e-54b2-ae03-3b83e0febbc5
-- title:
--   T: cm Elliptic Curve exists of uniformisation
-- statement:
--   The T construction uses the cm Elliptic Curve exists of uniformisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmEllipticCurveExistsOfUniformisationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmEllipticCurveExistsOfUniformisationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEllipticCurveExistsOfUniformisation
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEllipticCurveExistsOfUniformisationStatement
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmEllipticCurve_exists_of_uniformisation : ThetaUnifAV → Out.PolBaseChangeSt → (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → CMCurve := by sorry
