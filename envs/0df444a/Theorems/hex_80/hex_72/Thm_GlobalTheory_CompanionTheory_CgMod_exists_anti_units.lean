-- Prove2me | Theorems.hex_80.hex_72.Thm_GlobalTheory_CompanionTheory_CgMod_exists_anti_units
-- name    : GlobalTheory.CompanionTheory.CgMod.exists_anti_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:31:41.333672+00:00
-- url     : https://prove2.me/theorems/8072a4cc-bf09-5379-b4d4-5930ccba3550
-- title:
--   Cg Mod: exists anti units
-- statement:
--   The Cg Mod construction uses the exists anti units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureConjugation.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureConjugation.lean#L141-L146

import Mathlib
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompChar
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalThetaIntegralSiegelRuleDoubledWeil
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_b2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongr
import Definitions.hex_8b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureConjugation
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CgMod
open GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.HermVol
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.CgMod.exists_anti_units (D : D7) : ∃ d e : AE D, d * e = 1 ∧ cA D d = -d ∧ cA D e = -e := by sorry
