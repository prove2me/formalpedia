-- Prove2me | Theorems.hex_71.hex_ef.Thm_GlobalTheory_NormDown_dvd_of_map_dvd
-- name    : GlobalTheory.NormDown.dvd_of_map_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:44:16.949367+00:00
-- url     : https://prove2.me/theorems/71ef3898-d606-5b67-b7a1-bd45eccc008e
-- title:
--   Norm Down: dvd of map dvd
-- statement:
--   The Norm Down construction uses the dvd of map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDescentIdealThetaModelToClopenComponent.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDescentIdealThetaModelToClopenComponent.lean#L18-L29

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_72.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExistsAfterFiniteExtensionOfCompleteDVRStatement
import Definitions.hex_58.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealSheafFiniteOpenClosedImageStatement
import Definitions.hex_73.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealThetaModelToClopenComponent
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_AssocDescent_dvd_of_map_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.NormDown

theorem GlobalTheory.NormDown.dvd_of_map_dvd {V V' : Type} [CommRing V] [IsDomain V] [ValuationRing V] [CommRing V'] [IsDomain V']
    (h : V →+* V') (hi : Function.Injective h) [IsLocalHom h] {x y : V} (hxy : h x ∣ h y) : x ∣ y := by sorry
