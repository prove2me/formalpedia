-- Prove2me | Theorems.hex_5b.hex_e8.Thm_Formalism_MainNotions_GL3Theta_relative_determinant_of_split_model
-- name    : Formalism.MainNotions.GL3Theta.relative_determinant_of_split_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:48.006835+00:00
-- url     : https://prove2.me/theorems/5be801f3-e5ca-5d33-b5fc-1949816961f7
-- title:
--   GL3 Theta: relative determinant of split model
-- statement:
--   The GL3 Theta construction uses the relative determinant of split model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L934-L937
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L934-L937

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.GL3Theta.relative_determinant_of_split_model (D : D7) (h : SplitModelProperties D) : Pinned D → relDetP D ∧ PowRatAll D := by sorry
