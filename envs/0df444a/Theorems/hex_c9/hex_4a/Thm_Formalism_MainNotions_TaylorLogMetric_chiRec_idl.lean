-- Prove2me | Theorems.hex_c9.hex_4a.Thm_Formalism_MainNotions_TaylorLogMetric_chiRec_idl
-- name    : Formalism.MainNotions.TaylorLogMetric.chiRec_idl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:05:57.483086+00:00
-- url     : https://prove2.me/theorems/c94ae9a8-a9f4-4f37-8a2c-11fdf07add30
-- title:
--   Taylor Log Metric: chi Rec idl
-- statement:
--   The Taylor Log Metric construction uses the chi Rec idl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TaylorLogMetric.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TaylorLogMetric.lean#L80-L84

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

theorem Formalism.MainNotions.TaylorLogMetric.chiRec_idl (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (h : Function.Injective idl) (x : D.Dt ⧸ D.UO) :
    chiRec D idl (idl x) = ((chiQ D x : ℂˣ) : ℂ) := by sorry
