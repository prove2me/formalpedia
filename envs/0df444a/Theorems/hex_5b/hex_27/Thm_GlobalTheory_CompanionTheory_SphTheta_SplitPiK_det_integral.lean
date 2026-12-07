-- Prove2me | Theorems.hex_5b.hex_27.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitPiK_det_integral
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitPiK.det_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:22.706436+00:00
-- url     : https://prove2.me/theorems/5b27ccfb-e984-5b4c-8a71-b60560761c02
-- title:
--   Split Pi K: det integral
-- statement:
--   The Split Pi K construction uses the det integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedMaxCompactVector.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedMaxCompactVector.lean#L14-L27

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

theorem GlobalTheory.CompanionTheory.SphTheta.SplitPiK.det_integral {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    (k.val).det ∈ 𝒪[F] ∧ ((k.val).det)⁻¹ ∈ 𝒪[F] := by sorry
