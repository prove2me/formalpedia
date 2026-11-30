-- Prove2me | Theorems.hex_82.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_finite_of_ne_bot
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_of_ne_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:30.191933+00:00
-- url     : https://prove2.me/theorems/82d2b24f-35ff-4931-91ee-52199fdc0e84
-- title:
--   Relative Different Values: finite of ne bot
-- statement:
--   The Relative Different Values construction uses the finite of ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L65-L67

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_of_ne_bot {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) : FiniteMultiplicity P.asIdeal I := by sorry
