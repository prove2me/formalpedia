-- Prove2me | Theorems.hex_5e.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_finite_span
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:26.707331+00:00
-- url     : https://prove2.me/theorems/5e22bfae-ee78-5f48-a41a-058a3e56bd0a
-- title:
--   Relative Different Values: finite span
-- statement:
--   The Relative Different Values construction uses the finite span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L73-L75

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_span {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (hp : p.Prime) : FiniteMultiplicity P.asIdeal (Ideal.span {(p : 𝓞 E)}) := by sorry
