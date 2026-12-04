-- Prove2me | Theorems.hex_c5.hex_1d.Thm_GlobalTheory_T_connected_fibers_stableUnderSpecialization
-- name    : GlobalTheory.T.connected_fibers_stableUnderSpecialization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:38:21.433401+00:00
-- url     : https://prove2.me/theorems/c51dcd54-6c8c-51cd-93bf-c55474991376
-- title:
--   T: connected fibers stable Under Specialization
-- statement:
--   The T construction uses the connected fibers stable Under Specialization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ConnectedFibersStableUnderSpecializationStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ConnectedFibersStableUnderSpecializationStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_f9.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedFibersStableUnderSpecialization
import Definitions.hex_70.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedFibersStableUnderSpecializationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

theorem GlobalTheory.T.connected_fibers_stableUnderSpecialization : ∀ (k : Type) [CommRing k] [IsNoetherianRing k] (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G], Smooth G.hom → IsProper G.hom → StableUnderSpecialization {x : PrimeSpectrum k | GeometricallyConnected (pullback.snd G.hom (spMap (algebraMap k x.asIdeal.ResidueField)))} := by sorry
