-- Prove2me | Theorems.hex_a3.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_GR_gauss_value
-- name    : GlobalTheory.CompanionTheory.Ar.GR.gauss_value
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:56:07.18067+00:00
-- url     : https://prove2.me/theorems/a35b8884-9f56-52ac-8a0f-8f736f4fb2e1
-- title:
--   GR: gauss value
-- statement:
--   The GR construction uses the gauss value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussSumValuationTeichmuller.lean#L75-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussSumValuationTeichmuller.lean#L75-L146

import Mathlib
import Definitions.hex_0d.hex_e7.Def_ReciprocityTheory_DualLattices_SumInvMulTrace
import Definitions.hex_5b.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardLe
import Definitions.hex_4f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussSumValuationTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.gauss_value : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → Fintype.card F ≠ 2 → ∀ σ : MulChar F R, (∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) → ∀ ψ : AddChar F C, ψ ≠ 1 → v (∑ a, algebraMap R C (σ⁻¹ a) * ψ a) ^ (p - 1) = v (p : C) := by sorry
