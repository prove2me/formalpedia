-- Prove2me | Theorems.hex_cb.hex_95.Thm_GlobalTheory_IntegralFinAdele_eq_zero_of_forall_mul
-- name    : GlobalTheory.IntegralFinAdele.eq_zero_of_forall_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:06.472117+00:00
-- url     : https://prove2.me/theorems/cb95d5b1-8fe9-5efb-8fbc-f57b84ff9604
-- title:
--   Integral Fin Adele: eq zero of forall mul
-- statement:
--   The Integral Fin Adele construction uses the eq zero of forall mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IntegralFiniteAdeleCompactClosedMultiples.lean#L31-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IntegralFiniteAdeleCompactClosedMultiples.lean#L31-L53

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IntegralFinAdele
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.IntegralFinAdele.eq_zero_of_forall_mul (a : FiniteAdeleRing (𝓞 F) F)
    (h : ∀ M : ℕ, 0 < M → ∃ c : FiniteAdeleRing (𝓞 F) F,
      (∀ v, c v ∈ HeightOneSpectrum.adicCompletionIntegers F v) ∧
        a = (M : FiniteAdeleRing (𝓞 F) F) * c) : a = 0 := by sorry
