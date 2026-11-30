-- Prove2me | Theorems.hex_b6.hex_bb.Thm_Formalism_MainNotions_flipOneThree_Pf_weylDim_add_const
-- name    : Formalism.MainNotions.flipOneThree.Pf.weylDim_add_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:55.129155+00:00
-- url     : https://prove2.me/theorems/b6bba747-47ca-5e44-ba12-7443d7053c0d
-- title:
--   Pf: weyl Dim add const
-- statement:
--   The Pf construction uses the weyl Dim add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L29-L32

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.weylDim_add_const (n : ℕ) (lam : Fin n → ℤ) (d : ℤ) : weylDim n (fun i => lam i + d) = weylDim n lam := by sorry
