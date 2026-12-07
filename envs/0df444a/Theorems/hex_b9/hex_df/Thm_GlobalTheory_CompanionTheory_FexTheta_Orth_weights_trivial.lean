-- Prove2me | Theorems.hex_b9.hex_df.Thm_GlobalTheory_CompanionTheory_FexTheta_Orth_weights_trivial
-- name    : GlobalTheory.CompanionTheory.FexTheta.Orth.weights_trivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:59.147093+00:00
-- url     : https://prove2.me/theorems/b9df13d5-57bb-5224-a8a7-989dcb7a7059
-- title:
--   Orth: weights trivial
-- statement:
--   The Orth construction uses the weights trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharactersTrivialOfNonzeroAverage.lean#L157-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharactersTrivialOfNonzeroAverage.lean#L157-L207

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fa.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSumStatement
import Definitions.hex_e1.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphismStatement
import Definitions.hex_51.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuationStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_19.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharactersTrivialOfNonzeroAverage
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Orth
open GlobalTheory.CompanionTheory.FexTheta.ProdSum GlobalTheory.CompanionTheory.ThetaUnits
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}

theorem GlobalTheory.CompanionTheory.FexTheta.Orth.weights_trivial : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ (c : HeckeCharacter K)
  (M : ∀ v : Pl, LM c v), AdmM M → ∀ R : Finset (Pl →₀ ℤ), IsReps M R → ∀ Sv : Finset Pl, GoodSv M Sv →
  (∀ κ ∈ K1 K, ∏ᶠ v, (M v).ct (k1 (M v) κ) = 1) → (∑ m ∈ R, ∫ u, ctM M Sv m u ∂muU Sv) ≠ 0 →
  ∀ (v : Pl) (x : (Qv v)ˣ), (M v).ct x = 1 := by sorry
