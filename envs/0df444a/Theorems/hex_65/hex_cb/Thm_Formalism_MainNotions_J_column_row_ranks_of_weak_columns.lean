-- Prove2me | Theorems.hex_65.hex_cb.Thm_Formalism_MainNotions_J_column_row_ranks_of_weak_columns
-- name    : Formalism.MainNotions.J.column_row_ranks_of_weak_columns
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:07:52.782985+00:00
-- url     : https://prove2.me/theorems/65cbf487-8160-5f02-b50d-779bfac50f90
-- title:
--   J: column row ranks of weak columns
-- statement:
--   The J construction uses the column row ranks of weak columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLu.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLu.lean#L65-L67

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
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
open NumberField Formalism.BasicNotions

theorem Formalism.MainNotions.J.column_row_ranks_of_weak_columns (D : D7) (Lv : LevelData D) (h4 : StandardLattice.Conclusion4f D Lv) (h2 : StandardLattice.VolumeEqMass₂ D)
    (hD : StandardLattice.FactDstar D) (hc : ColHyp0 D) : LocalBesselAndTopKernel.FamilyMidVolume D := by sorry
