-- Prove2me | Theorems.hex_c9.hex_62.Thm_Formalism_MainNotions_StandardLattice_column_lemma_family_of_definite
-- name    : Formalism.MainNotions.StandardLattice.column_lemma_family_of_definite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:37:45.033539+00:00
-- url     : https://prove2.me/theorems/c96206b5-210e-4f41-a396-2e5c05958c7c
-- title:
--   Standard Lattice: column lemma family of definite
-- statement:
--   The Standard Lattice construction uses the column lemma family of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L90-L93

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.StandardLattice.column_lemma_family_of_definite {eps : ℝ} (Fm : FamP eps) (C₄ C₅ : ℝ) (h : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅)
    (hD : ∀ x (i : Fm.Ix x), Gram0Def (Fm.D x i)) : StandardLattice.FamilyLevelConditionAdmitted Fm := by sorry
