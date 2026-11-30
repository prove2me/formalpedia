-- Prove2me | Theorems.hex_8b.hex_7c.Thm_Formalism_MainNotions_J_family_column_row_ranks_of_columns
-- name    : Formalism.MainNotions.J.family_column_row_ranks_of_columns
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:11.339056+00:00
-- url     : https://prove2.me/theorems/8b7c3733-14eb-5103-bb1f-9d108ae4d8ee
-- title:
--   J: family column row ranks of columns
-- statement:
--   The J construction uses the family column row ranks of columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLq.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLq.lean#L136-L143

import Mathlib
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Finset NumberField IsDedekindDomain Formalism.BasicNotions

theorem Formalism.MainNotions.J.family_column_row_ranks_of_columns {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C0 Cg cb Cu cT CT : ℝ)
    (h : S.OwnEv Fm fun C' Cl x i => LocalBesselAndTopKernel.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl Cg cb Cu cT CT →
      (∃ Lv : LevelData (Fm.D x i), StandardLattice.Conclusion4f (Fm.D x i) Lv) ∧ StandardLattice.VolumeEqMass₂ (Fm.D x i) ∧ StandardLattice.FactDstar (Fm.D x i) ∧
        ColHyp (Fm.D x i)) :
    LocalBesselAndTopKernel.FamilyRanksHypothesis Fm C0 Cg cb Cu cT CT := by sorry
