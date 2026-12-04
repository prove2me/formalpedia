-- Prove2me | Theorems.hex_9f.hex_b2.Thm_GlobalTheory_redGL_sum
-- name    : GlobalTheory.redGL_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:38:58.110241+00:00
-- url     : https://prove2.me/theorems/9fb25b13-eb44-5e58-977c-0b2e029039c3
-- title:
--   Global Theory: red GL sum
-- statement:
--   The Global Theory construction uses the red GL sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L11-L25

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.redGL_sum {ι : Type} (P : HeightOneSpectrum (𝓞 E)) (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, IntAt P (f i)) :
    IntAt P (∑ i ∈ s, f i) ∧ redP P (∑ i ∈ s, f i) = ∑ i ∈ s, redP P (f i) := by sorry
