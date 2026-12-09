-- Prove2me | Theorems.hex_58.hex_08.Thm_Formalism_L2_Col_per_onto_dat
-- name    : Formalism.L2.Col.per_onto_dat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:42:55.067379+00:00
-- url     : https://prove2.me/theorems/5808c3df-5287-54ab-94b1-c60310968b0a
-- title:
--   Col: per onto dat
-- statement:
--   The Col construction uses the per onto dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPerDat.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPerDat.lean#L8-L12

import Definitions.hex_e5.hex_d2.Def_Formalism_LocalToGlobal_Columns_WordFin
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Definitions.hex_9c.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedPerDat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col

theorem Formalism.L2.Col.per_onto_dat (d : ColDat) (a : ColArgs d) :
    (∀ z ∈ (ptEv (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx).Fi, ∃ F, jMCL (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx a.rowOk F = z) ∧
      ∀ F, jMCL (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx a.rowOk F ∈ (ptEv (Pr := d.Pr) d.W d.levP d.σ₀ d.star_cx).Fi := by sorry
