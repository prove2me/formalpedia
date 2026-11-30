-- Prove2me | Theorems.hex_d0.hex_7d.Thm_Formalism_MainNotions_LemmaBAlt_joinI_pl
-- name    : Formalism.MainNotions.LemmaBAlt.joinI_pl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:26:38.176262+00:00
-- url     : https://prove2.me/theorems/d07d84f5-aba7-5695-a0f7-bb4e318f4d79
-- title:
--   Lemma BAlt: join I pl
-- statement:
--   The Lemma BAlt construction uses the join I pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L154-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L154-L165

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

theorem Formalism.MainNotions.LemmaBAlt.joinI_pl {r K : ℕ} (I' : ℤ → Finset (Fin r)) (I'' : ℤ → Finset (Fin K)) (c : ℤ) :
    (univ.filter fun a => Fin.castAdd K a ∈ joinI I' I'' c) = I' c := by sorry
