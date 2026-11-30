-- Prove2me | Theorems.hex_9f.hex_d2.Thm_Formalism_MainNotions_TaylorLogMetric_isChi_chiRec
-- name    : Formalism.MainNotions.TaylorLogMetric.isChi_chiRec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:20.56354+00:00
-- url     : https://prove2.me/theorems/9fd2fe8c-7ce4-5e8c-9199-d53c0a3eaf7e
-- title:
--   Taylor Log Metric: is Chi chi Rec
-- statement:
--   The Taylor Log Metric construction uses the is Chi chi Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TaylorLogMetric.lean#L224-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TaylorLogMetric.lean#L224-L235

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open NumberField Formalism.BasicNotions Classical
open scoped Pointwise

theorem Formalism.MainNotions.TaylorLogMetric.isChi_chiRec (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (h : RelDetPinned D idl) :
    IsChi D (chiRec D idl) := by sorry
