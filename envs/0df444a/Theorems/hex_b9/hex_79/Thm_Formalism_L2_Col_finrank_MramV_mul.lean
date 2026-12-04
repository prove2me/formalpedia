-- Prove2me | Theorems.hex_b9.hex_79.Thm_Formalism_L2_Col_finrank_MramV_mul
-- name    : Formalism.L2.Col.finrank_MramV_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:18:38.575238+00:00
-- url     : https://prove2.me/theorems/b9799828-1167-5990-aeb1-70b91845d6bb
-- title:
--   Col: finrank Mram V mul
-- statement:
--   The Col construction uses the finrank Mram V mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L341-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L341-L352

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

theorem Formalism.L2.Col.finrank_MramV_mul (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) :
    finrank X.K (MramV W Ch u) * (Pr.T u - 1) ^ X.f = finrank X.K (MfV W Ch u) * (Pr.T u - 2) ^ X.f := by sorry
