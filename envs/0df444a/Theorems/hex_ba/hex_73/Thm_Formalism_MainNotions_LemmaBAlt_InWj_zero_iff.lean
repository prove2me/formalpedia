-- Prove2me | Theorems.hex_ba.hex_73.Thm_Formalism_MainNotions_LemmaBAlt_InWj_zero_iff
-- name    : Formalism.MainNotions.LemmaBAlt.InWj_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:14:28.935169+00:00
-- url     : https://prove2.me/theorems/ba738336-cc0a-5dd8-9d9c-31a7b704a2d1
-- title:
--   Lemma BAlt: In Wj zero iff
-- statement:
--   The Lemma BAlt construction uses the In Wj zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L395-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L395-L396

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

theorem Formalism.MainNotions.LemmaBAlt.InWj_zero_iff {σ : Type} (w : O) (P : MvPolynomial σ (KK O)) : InWj w P 0 ↔ InA P := by sorry
