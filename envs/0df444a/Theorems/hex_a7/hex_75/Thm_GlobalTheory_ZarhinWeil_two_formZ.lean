-- Prove2me | Theorems.hex_a7.hex_75.Thm_GlobalTheory_ZarhinWeil_two_formZ
-- name    : GlobalTheory.ZarhinWeil.two_formZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:40:49.341901+00:00
-- url     : https://prove2.me/theorems/a7753a77-4442-536a-8d3c-4147056446db
-- title:
--   Zarhin Weil: two form Z
-- statement:
--   The Zarhin Weil construction uses the two form Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingDiagonalZarhinBundleEqZetaPow.lean#L179-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingDiagonalZarhinBundleEqZetaPow.lean#L179-L200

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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.ZarhinWeil.two_formZ : ∀ (d h : ℕ) (a b : Fin 8 → (Fin h ⊕ Fin h → ℤ)), 2 * GlobalTheory.ZarhinFam.formZ d h a b = (∑ i : Fin 4, (omegaStd (a (Fin.castAdd 4 i)) (b (Fin.castAdd 4 i)) + omegaStd (a (Fin.castAdd 4 i)) (b (Fin.castAdd 4 i)))) + (∑ i : Fin 4, ∑ j : Fin 4, 2 * GlobalTheory.ZarhinFam.quat d j i * (omegaStd (a (Fin.castAdd 4 i)) (b (Fin.natAdd 4 j)) + omegaStd (a (Fin.natAdd 4 j)) (b (Fin.castAdd 4 i)))) + ∑ j : Fin 4, (omegaStd (d • a (Fin.natAdd 4 j)) (b (Fin.natAdd 4 j)) + omegaStd (a (Fin.natAdd 4 j)) (d • b (Fin.natAdd 4 j))) := by sorry
