-- Prove2me | Theorems.hex_4f.hex_f4.Thm_UpperTheory_V_Ws_card_globalCocycles_le_of_iwasawaRank
-- name    : UpperTheory.V.Ws.card_globalCocycles_le_of_iwasawaRank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:06:48.679712+00:00
-- url     : https://prove2.me/theorems/4ff48294-c01c-5dbc-a32e-6d202ee0a1be
-- title:
--   Ws: card global Cocycles le of iwasawa Rank
-- statement:
--   The Ws construction uses the card global Cocycles le of iwasawa Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/CardGlobalCocyclesLeOfIwasawaRank.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/CardGlobalCocyclesLeOfIwasawaRank.lean#L18-L66

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_fe.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_ExistsZmodPrimeRepresentationOfTorsion
import Definitions.hex_13.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_DescGS
import Definitions.hex_25.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_ExistsComplexConjugationAtRealPlace
import Definitions.hex_c1.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_GwCount
import Definitions.hex_cd.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_CardGlobalCocyclesLeOfIwasawaRank
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical

theorem UpperTheory.V.Ws.card_globalCocycles_le_of_iwasawaRank :
    CohomologyHyp → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Finite M], (∀ m : M, l • m = 0) → ∀ (ρ : Representation R (G F Ω) M) (K : Subgroup (G F Ω)) (N r g : ℕ), l ≠ 2 → N ≠ 0 → l ∣ N → (plDvd F N).ncard ≤ g → (∀ σ ∈ ineOff F Ω N, ∀ m, ρ σ m = m) → K.Normal → IsOpen (K : Set (G F Ω)) → ¬ l ∣ K.index → (∀ σ ∈ K, ∀ m, ρ σ m = m) → K ≤ (cycMod F Ω l 1).ker → XRk l 1 K r → CardLe (cocOff ρ (ineOff F Ω N)) (Nat.card M ^ (r + 2 + g + Module.finrank ℚ F)) ∧ (IsTotallyReal F → (∀ σ : G F Ω, IsCC σ → ∀ m, ρ σ m = m) → CardLe (cocOff ρ (ineOff F Ω N)) (Nat.card M ^ (r + 2 + g))) := by sorry
