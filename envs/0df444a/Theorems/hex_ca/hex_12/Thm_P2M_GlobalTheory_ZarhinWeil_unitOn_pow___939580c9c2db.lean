-- Prove2me | Theorems.hex_ca.hex_12.Thm_P2M_GlobalTheory_ZarhinWeil_unitOn_pow___939580c9c2db
-- name    : P2M_GlobalTheory_ZarhinWeil_unitOn_pow___939580c9c2db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:43:50.208565+00:00
-- url     : https://prove2.me/theorems/ca1293d2-6db2-5b7f-a57d-fb7e7c6888fe
-- title:
--   P2 M Global Theory Zarhin Weil unit On pow   939580c9c2db: P2 M Global Theory Zarhin Weil unit On pow   939580c9c2db
-- statement:
--   The P2 M Global Theory Zarhin Weil unit On pow   939580c9c2db construction uses the P2 M Global Theory Zarhin Weil unit On pow   939580c9c2db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingDiagonalZarhinBundleEqZetaPow.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingDiagonalZarhinBundleEqZetaPow.lean#L26-L26

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCommutatorPairingConstHolomorphicFamilyAn
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_1e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingDiagonalPullbackEq
import Definitions.hex_72.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductRelationAlgebraicClauses
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_4f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductMkPointBasicFacts
import Definitions.hex_fb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieModelIsBaseChange
import Definitions.hex_f9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingDiagonalZarhinBundleEqZetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory.CechPic GlobalTheory.AbDual
noncomputable section
open GlobalTheory GlobalTheory.ZarhinWeil

theorem P2M_GlobalTheory_ZarhinWeil_unitOn_pow___939580c9c2db {k : Type} [CommRing k] (u : kˣ) (n : ℕ) : unitOn (u ^ n) = unitOn u ^ n := by sorry

alias «GlobalTheory».«ZarhinWeil».«unitOn_pow''» := P2M_GlobalTheory_ZarhinWeil_unitOn_pow___939580c9c2db
