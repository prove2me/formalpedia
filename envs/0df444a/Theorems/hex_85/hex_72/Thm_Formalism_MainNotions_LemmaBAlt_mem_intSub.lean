-- Prove2me | Theorems.hex_85.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_mem_intSub
-- name    : Formalism.MainNotions.LemmaBAlt.mem_intSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:47:11.900333+00:00
-- url     : https://prove2.me/theorems/85729c47-3fe5-43b0-81f1-b4d1e232bcd4
-- title:
--   Lemma BAlt: mem int Sub
-- statement:
--   The Lemma BAlt construction uses the mem int Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L401-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L401-L404

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]

theorem Formalism.MainNotions.LemmaBAlt.mem_intSub {σ : Type} (P : MvPolynomial σ (KK O)) : P ∈ intSub O σ ↔ InA P := by sorry
