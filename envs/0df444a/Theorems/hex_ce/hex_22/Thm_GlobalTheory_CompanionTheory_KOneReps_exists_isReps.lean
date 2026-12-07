-- Prove2me | Theorems.hex_ce.hex_22.Thm_GlobalTheory_CompanionTheory_KOneReps_exists_isReps
-- name    : GlobalTheory.CompanionTheory.KOneReps.exists_isReps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:27.920221+00:00
-- url     : https://prove2.me/theorems/ce220844-bfa7-5735-85f4-0405c0238d8c
-- title:
--   KOne Reps: exists is Reps
-- statement:
--   The KOne Reps construction uses the exists is Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRepresentativesForAdmissibleData.lean#L397-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRepresentativesForAdmissibleData.lean#L397-L410

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_77.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
import Definitions.hex_55.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepresentativesForAdmissibleData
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KOneReps
variable {K : Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
variable {c : HeckeCharacter K} {v : Pl}

theorem GlobalTheory.CompanionTheory.KOneReps.exists_isReps : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
    ∀ (c : HeckeCharacter K) (M : ∀ v : Pl, LM c v), AdmM M → ∃ R : Finset (Pl →₀ ℤ), IsReps M R := by sorry
