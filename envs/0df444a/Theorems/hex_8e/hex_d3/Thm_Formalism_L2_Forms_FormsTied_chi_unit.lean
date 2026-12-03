-- Prove2me | Theorems.hex_8e.hex_d3.Thm_Formalism_L2_Forms_FormsTied_chi_unit
-- name    : Formalism.L2.Forms.FormsTied.chi_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:35:21.751087+00:00
-- url     : https://prove2.me/theorems/8ed3de58-17d9-5092-9575-ff8bec247f65
-- title:
--   Forms Tied: chi unit
-- statement:
--   The Forms Tied construction uses the chi unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/RankEqFirstLevel.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/RankEqFirstLevel.lean#L115-L117

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Forms.FormsTied.chi_unit {D : D7} {u : D.what₂.Word} (T : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m)
    (x : (T.cls i hi).lev.U) : ‖(((T.cls i hi).lev.chi x : ℂˣ) : ℂ)‖ = 1 := by sorry
