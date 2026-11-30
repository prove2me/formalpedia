-- Prove2me | Theorems.hex_a5.hex_b5.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNat
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:12:39.281751+00:00
-- url     : https://prove2.me/theorems/a5b58538-d7f1-44ae-b114-43f4a8b12184
-- title:
--   Annihilator Quotient Finite: ord Nat
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L67-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L67-L95

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNat :
    ∀ {A A' : Type*} [CommRing A] [CommRing A'] {M : Type*} [AddCommGroup M] [Module A M] {M' : Type*} [AddCommGroup M'] [Module A' M'] {I : Ideal A} {I' : Ideal A'} [IsHausdorff I' M'] {U e : Module.End A M} {U' e' : Module.End A' M'}, IsOrdProj I U e → IsOrdProj I' U' e' → ∀ (f : M →+ M'), (∀ x, f (U x) = U' (f x)) → (∀ k : ℕ, ∃ l : ℕ, ∀ x ∈ (I ^ l • ⊤ : Submodule A M), f x ∈ (I' ^ k • ⊤ : Submodule A' M')) → ∀ x, f (e x) = e' (f x) := by sorry
