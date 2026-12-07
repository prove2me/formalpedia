-- Prove2me | Theorems.hex_59.hex_42.Thm_GlobalTheory_T_theta_zero_term_norm_invariance
-- name    : GlobalTheory.T.theta_zero_term_norm_invariance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:16.154608+00:00
-- url     : https://prove2.me/theorems/594213b5-6821-51c1-ad1b-6f602af4f0a6
-- title:
--   T: theta zero term norm invariance
-- statement:
--   The T construction uses the theta zero term norm invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermNormInvarianceStatement.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermNormInvarianceStatement.lean#L25-L29

import Mathlib
import Definitions.hex_74.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermNormInvariance
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitValueZeroDiagonalNormStatement
import Definitions.hex_21.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldValueZeroDiagonalNormStatement
import Definitions.hex_fb.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonalStatement
import Definitions.hex_ad.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacterStatement
import Definitions.hex_8b.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRationalStatement
import Definitions.hex_4a.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormEqualsComplexAbsSqStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
import Definitions.hex_16.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermNormInvarianceStatement
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_zero_term_norm_invariance : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
  ∀ (DK : DatK K) (c : HeckeCharacter K) (n : ℤ) (t : ℝ) (S : Finset (PlK K)), AdmK DK c n t S →
  ∀ M : ∀ v : Pl, LM c v, AdmM M → (∀ (v : Pl) (x : (Qv v)ˣ), (M v).ct x = 1) → ∀ (κ : Kˣ) (g : G2),
    thT n t M (dg2 (pri (Units.map (Algebra.norm ℚ : K →* ℚ) κ)) 1 * g) 0 = thT n t M g 0 := by sorry
