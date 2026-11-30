-- Prove2me | Theorems.hex_8b.hex_5d.Thm_Formalism_MainNotions_Inhab_eq_tauOf
-- name    : Formalism.MainNotions.Inhab.eq_tauOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:04.219045+00:00
-- url     : https://prove2.me/theorems/8b5d07f0-9549-5904-81e6-e4b75e621604
-- title:
--   Inhab: eq tau Of
-- statement:
--   The Inhab construction uses the eq tau Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L347-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L347-L351

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)

theorem Formalism.MainNotions.Inhab.eq_tauOf (τ : D.what₂.Tau) (z : Bool × G.HH D) (h : (D.eTau τ : D.R.GG) = G.plGG D z) :
    τ = tauOf D z := by sorry
