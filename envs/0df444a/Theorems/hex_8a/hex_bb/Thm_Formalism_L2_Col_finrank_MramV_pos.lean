-- Prove2me | Theorems.hex_8a.hex_bb.Thm_Formalism_L2_Col_finrank_MramV_pos
-- name    : Formalism.L2.Col.finrank_MramV_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:20.406684+00:00
-- url     : https://prove2.me/theorems/8abb85b6-50de-54e8-b522-0984eea51c97
-- title:
--   Col: finrank Mram V pos
-- statement:
--   The Col construction uses the finrank Mram V pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L354-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L354-L361

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.finrank_MramV_pos (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (hT : 2 < Pr.T u) : 0 < finrank X.K (MramV W Ch u) := by sorry
