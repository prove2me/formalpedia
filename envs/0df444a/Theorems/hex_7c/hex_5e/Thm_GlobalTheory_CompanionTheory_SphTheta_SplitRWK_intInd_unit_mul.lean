-- Prove2me | Theorems.hex_7c.hex_5e.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRWK_intInd_unit_mul
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitRWK.intInd_unit_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:03.53271+00:00
-- url     : https://prove2.me/theorems/7c5e610a-b03e-5cd1-8c8f-02694265e944
-- title:
--   Split RWK: int Ind unit mul
-- statement:
--   The Split RWK construction uses the int Ind unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilMaxCompactFixedVector.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilMaxCompactFixedVector.lean#L65-L71

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_db.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilMaxCompactFixedVector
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
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRWK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SphTheta.SplitRWK.intInd_unit_mul {u v : F} (hu : u ∈ 𝒪[F]) (hv : v ∈ 𝒪[F]) (huv : u * v = 1) (x : F) :
    intInd (u * x) = intInd x := by sorry
