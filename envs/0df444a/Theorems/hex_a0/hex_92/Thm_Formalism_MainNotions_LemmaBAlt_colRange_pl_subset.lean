-- Prove2me | Theorems.hex_a0.hex_92.Thm_Formalism_MainNotions_LemmaBAlt_colRange_pl_subset
-- name    : Formalism.MainNotions.LemmaBAlt.colRange_pl_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:14:50.092228+00:00
-- url     : https://prove2.me/theorems/a0922ad1-5b26-5e10-803c-8635241afea0
-- title:
--   Lemma BAlt: col Range pl subset
-- statement:
--   The Lemma BAlt construction uses the col Range pl subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L119-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L119-L135

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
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

theorem Formalism.MainNotions.LemmaBAlt.colRange_pl_subset {N r K : ℕ} (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ) :
    colRange nu ⊆ colRange (joinPT nu ka) ∧ colRange ka ⊆ colRange (joinPT nu ka) := by sorry
