-- Prove2me | Theorems.hex_4a.hex_7a.Thm_GlobalTheory_ZarhinWeil_omegaStd_nsmul_right
-- name    : GlobalTheory.ZarhinWeil.omegaStd_nsmul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:42:53.732329+00:00
-- url     : https://prove2.me/theorems/4a7aa92a-dcfa-5434-877c-efff23dbbd03
-- title:
--   Zarhin Weil: omega Std nsmul right
-- statement:
--   The Zarhin Weil construction uses the omega Std nsmul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingDiagonalZarhinBundleEqZetaPow.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingDiagonalZarhinBundleEqZetaPow.lean#L173-L177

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

theorem GlobalTheory.ZarhinWeil.omegaStd_nsmul_right {h : ℕ} (n : ℕ) (x y : Fin h ⊕ Fin h → ℤ) :
    omegaStd x (n • y) = n * omegaStd x y := by sorry
