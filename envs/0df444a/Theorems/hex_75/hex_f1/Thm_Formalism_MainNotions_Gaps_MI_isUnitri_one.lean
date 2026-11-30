-- Prove2me | Theorems.hex_75.hex_f1.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_one
-- name    : Formalism.MainNotions.Gaps.MI.isUnitri_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:21:00.839593+00:00
-- url     : https://prove2.me/theorems/75f1acfe-bfa6-55af-9eaa-d05948907191
-- title:
--   MI: is Unitri one
-- statement:
--   The MI construction uses the is Unitri one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean#L43-L44

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}

theorem Formalism.MainNotions.Gaps.MI.isUnitri_one : IsUnitri (1 : Matrix (Fin k) (Fin k) F) := by sorry
