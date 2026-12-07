-- Prove2me | Theorems.hex_cb.hex_71.Thm_UpperTheory_V_B1_ineSpan
-- name    : UpperTheory.V.B1.ineSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:11.669297+00:00
-- url     : https://prove2.me/theorems/cb71a2e1-6381-5dda-a232-88c8d5f4f7aa
-- title:
--   B1: ine Span
-- statement:
--   The B1 construction uses the ine Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/IneSpan.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/IneSpan.lean#L7-L25

import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
import Definitions.hex_3a.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_Minkowski
import Definitions.hex_a3.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_PlacesQ
import Definitions.hex_af.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_IneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.B1

theorem UpperTheory.V.B1.ineSpan :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : Subgroup (G ℚ Ω)) (S : Finset ℕ) (B : ℕ → ValuationSubring Ω), IsOpen (N : Set (G ℚ Ω)) → commutator (G ℚ Ω) ≤ N →
    (∀ p ∈ S, p.Prime ∧ (B p).valuation (p : Ω) < 1) →
    (∀ B' : ValuationSubring Ω, (∀ p ∈ S, ¬ B'.valuation (p : Ω) < 1) → Ine (F := ℚ) B' ≤ N) → N ⊔ (⨆ p ∈ S, Ine (F := ℚ) (B p)) = ⊤ := by sorry
