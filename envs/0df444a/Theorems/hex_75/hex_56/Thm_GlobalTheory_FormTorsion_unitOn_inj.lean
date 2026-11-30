-- Prove2me | Theorems.hex_75.hex_56.Thm_GlobalTheory_FormTorsion_unitOn_inj
-- name    : GlobalTheory.FormTorsion.unitOn_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:31:42.356357+00:00
-- url     : https://prove2.me/theorems/7556781c-8118-5d6d-a7aa-4ed7dc7394e4
-- title:
--   Form Torsion: unit On inj
-- statement:
--   The Form Torsion construction uses the unit On inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/WeilPairingTorsionBasisSymplectic.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/WeilPairingTorsionBasisSymplectic.lean#L30-L31

import Mathlib
import Definitions.hex_f7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinCombStatement
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelProdPow
import Definitions.hex_64.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingTorsionBasisSymplectic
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.FormTorsion

theorem GlobalTheory.FormTorsion.unitOn_inj {R : Type} [CommRing R] : Function.Injective (unitOn (R := R)) := by sorry
