-- Prove2me | Theorems.hex_91.hex_41.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitPiK_modulus_of_unit
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitPiK.modulus_of_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:40.023351+00:00
-- url     : https://prove2.me/theorems/91416205-0e19-5910-94d0-1928bfaf8b41
-- title:
--   Split Pi K: modulus of unit
-- statement:
--   The Split Pi K construction uses the modulus of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedMaxCompactVector.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedMaxCompactVector.lean#L29-L36

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_be.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedMaxCompactVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitPiK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SphTheta.SplitPiK.modulus_of_unit {u : F} (hu0 : u ≠ 0) (hu : u ∈ 𝒪[F]) (hv : u⁻¹ ∈ 𝒪[F]) : modulus u = 1 := by sorry
