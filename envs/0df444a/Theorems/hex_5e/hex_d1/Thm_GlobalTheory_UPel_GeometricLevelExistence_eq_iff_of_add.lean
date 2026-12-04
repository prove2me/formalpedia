-- Prove2me | Theorems.hex_5e.hex_d1.Thm_GlobalTheory_UPel_GeometricLevelExistence_eq_iff_of_add
-- name    : GlobalTheory.UPel.GeometricLevelExistence.eq_iff_of_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:22.403429+00:00
-- url     : https://prove2.me/theorems/5ed1fd06-3917-5926-b091-f55e8bf57524
-- title:
--   Geometric Level Existence: eq iff of add
-- statement:
--   The Geometric Level Existence construction uses the eq iff of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelGeometricFibre.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelGeometricFibre.lean#L27-L36

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_4c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorModuliWithSymplecticLevelRepresentab
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLevelFamily
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_3e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelGeometricFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.GeometricLevelExistence
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.UPel.GeometricLevelExistence.eq_iff_of_add {La G : Type} [AddGroup La] [Group G] (P : La → G)
    (hP : ∀ a b, P (a + b) = P a * P b) (a b : La) : P a = P b ↔ P (-a + b) = 1 := by sorry
