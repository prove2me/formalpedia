-- Prove2me | Theorems.hex_a8.hex_1d.Thm_GlobalTheory_CompanionTheory_HermCoord_exists_dual
-- name    : GlobalTheory.CompanionTheory.HermCoord.exists_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:24:13.653672+00:00
-- url     : https://prove2.me/theorems/a81d52d1-b2c4-5d1b-9a17-b438948b2e2a
-- title:
--   Herm Coord: exists dual
-- statement:
--   The Herm Coord construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesTracePairing.lean#L115-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesTracePairing.lean#L115-L153

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_42.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfMulUnimodular
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_33.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesTracePairing
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual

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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermCoord
variable {F E : Type} [Field F] [Field E] [Algebra F E] {r : ℕ}
variable [FiniteDimensional F E] [Algebra.IsSeparable F E] [CharZero F]

theorem GlobalTheory.CompanionTheory.HermCoord.exists_dual (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (r : ℕ) :
    ∃ (n : ℕ) (e e' : Fin n → Matrix (Fin r) (Fin r) E),
    (∀ i, ct σ (e i) = e i) ∧ (∀ i, ct σ (e' i) = e' i) ∧
    (∀ i j, (tF (e i) (e' j) : F) = if i = j then 1 else 0) ∧
    (∀ h : Matrix (Fin r) (Fin r) E, ct σ h = h → ∑ i, (tF (e' i) h : F) • e i = h) ∧
    (∀ h : Matrix (Fin r) (Fin r) E, ct σ h = h → ∑ i, (tF (e i) h : F) • e' i = h) := by sorry
