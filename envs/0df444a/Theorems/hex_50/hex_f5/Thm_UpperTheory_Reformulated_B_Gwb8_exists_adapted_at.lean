-- Prove2me | Theorems.hex_50.hex_f5.Thm_UpperTheory_Reformulated_B_Gwb8_exists_adapted_at
-- name    : UpperTheory.Reformulated.B.Gwb8.exists_adapted_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:30:53.906332+00:00
-- url     : https://prove2.me/theorems/50f5e841-a6cd-5658-abaa-3f9576f5f203
-- title:
--   Gwb8: exists adapted at
-- statement:
--   The Gwb8 construction uses the exists adapted at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsAdaptedAt.lean#L159-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsAdaptedAt.lean#L159-L219

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a0.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignatureBlockDiagonal
import Definitions.hex_02.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermitianPositiveSymplectic
import Definitions.hex_74.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceEqSumReCmType
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsAdaptedAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.Reformulated.B.Gwb8 Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict

theorem UpperTheory.Reformulated.B.Gwb8.exists_adapted_at :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E] {Ψ : Type}
      [inst_3 : Fintype Ψ] {j j' n g : ℕ} {Λ : Type} [inst_4 : AddCommGroup Λ]
      [inst_5 : _root_.Module (NumberField.RingOfIntegers E) Λ] {F : GlobalTheory.CompanionTheory.Ar.Cusp.UnivFam E Ψ j j' n g Λ}
      (C : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmb F) (R : GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat E g Λ),
      R.form = F.form →
        R.HasSig F.σ j j' →
          ∀ (τ : Ψ),
            ∃ (A : Matrix (Fin (j + j')) (GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Sg j j') ℂ),
              A.conjTranspose * C.sgr τ * A = GlobalTheory.CompanionTheory.Ar.Cusp.Dict.sgI j j' ∧
                (∀ (v : Fin j → ℂ), C.pPart R τ (A.mulVec (Sum.elim v (0 : Fin j' → ℂ))) = (0 : Fin g → ℂ)) ∧
                  ∀ (v : Fin j' → ℂ), C.pBar R τ (A.mulVec (Sum.elim (0 : Fin j → ℂ) v)) = (0 : Fin g → ℂ) := by sorry
