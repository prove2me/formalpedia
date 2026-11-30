-- Prove2me | Theorems.hex_b7.hex_60.Thm_Formalism_MainNotions_SelectionLemmas_Pf_family_degrees_admissible
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.family_degrees_admissible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:57.605208+00:00
-- url     : https://prove2.me/theorems/b760626d-47f4-52db-8014-c705e6269a7c
-- title:
--   Pf: family degrees admissible
-- statement:
--   The Pf construction uses the family degrees admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L108-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L108-L137

import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.family_degrees_admissible (hr : 0 < r) (hp : 0 < p) (hLL : ∀ j x, x ∈ X.F.LLset j → x ∈ X.toLate j)
    (la : Fin n' → Fin (r + K) → ℕ) (hla : la ∈ X.LA p K) (j : ℤ) :
    X.AdmLL p K j (X.nz p K la j) := by sorry
