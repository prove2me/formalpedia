-- Prove2me | Theorems.hex_ca.hex_52.Thm_GlobalTheory_Desc_hasExt_awayMap_of_charts
-- name    : GlobalTheory.Desc.hasExt_awayMap_of_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:39:49.844653+00:00
-- url     : https://prove2.me/theorems/ca52b21e-f321-5903-8ba1-ff47b95909e3
-- title:
--   Desc: has Ext away Map of charts
-- statement:
--   The Desc construction uses the has Ext away Map of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendsToSemiAbelianAwayOfCharts.lean#L32-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendsToSemiAbelianAwayOfCharts.lean#L32-L70

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoPreimageBasicOpen
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivClosure
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasExtOfSetup
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemePullbackOfIsPullback
import Definitions.hex_ea.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleDivSymm
import Definitions.hex_f8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianAwayOfCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc

theorem GlobalTheory.Desc.hasExt_awayMap_of_charts : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (f : R), f ≠ 0 → ∀ (A : Over (Sp (Localization.Away f))) [GrpObj A], IsAbelianScheme A → ∀ L : LB A.left, L.IsLB → RelAmple A L → (∀ x : Sp R, Nonempty (Chart (awayMap f) A x)) → HasExt (awayMap f) A := by sorry
