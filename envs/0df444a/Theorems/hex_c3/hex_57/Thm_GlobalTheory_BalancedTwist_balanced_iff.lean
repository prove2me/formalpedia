-- Prove2me | Theorems.hex_c3.hex_57.Thm_GlobalTheory_BalancedTwist_balanced_iff
-- name    : GlobalTheory.BalancedTwist.balanced_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:55.121197+00:00
-- url     : https://prove2.me/theorems/c357e924-791b-5a57-b28e-e77f159eb051
-- title:
--   Balanced Twist: balanced iff
-- statement:
--   The Balanced Twist construction uses the balanced iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/FrTruncFixIff.lean#L19-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/FrTruncFixIff.lean#L19-L68

import Mathlib
import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_16.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BalancedPairs
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FrTruncFixIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BalancedTwist
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.BalancedTwist.balanced_iff (c : Coeff l) {S : Type} [CommRing S] [Algebra c.F S] {d : ℕ}
    (A : 𝓞 E → Matrix (Fin d) (Fin d) S) (u : Lt1 Dw → Fin d → S)
    (heig : ∀ (a : 𝓞 E) (ℓ : Lt1 Dw), A a *ᵥ u ℓ = algebraMap c.F S (embK c ℓ.1 a) • u ℓ)
    (hsp : ∀ v : Fin d → S, ∃ a : Lt1 Dw → S, ∀ j, ∑ ℓ, a ℓ * u ℓ j = v j)
    (M : Fin d → Fin d → S) :
    (∀ a, (A a)ᵀ * Matrix.of M = Matrix.of M * A (H.bar a)) ↔
      ∀ ℓ ℓ' : Lt1 Dw, ∑ i, ∑ j, M i j * u ℓ i * u ℓ' j ≠ 0 → ℓ'.1 = ComplexEmbedding.conjugate ℓ.1 := by sorry
