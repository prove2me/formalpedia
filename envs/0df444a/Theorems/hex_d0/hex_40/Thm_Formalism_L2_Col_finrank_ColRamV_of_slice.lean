-- Prove2me | Theorems.hex_d0.hex_40.Thm_Formalism_L2_Col_finrank_ColRamV_of_slice
-- name    : Formalism.L2.Col.finrank_ColRamV_of_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:18:31.321908+00:00
-- url     : https://prove2.me/theorems/d040a7d2-abd4-5fc4-b6a5-9358fd13998c
-- title:
--   Col: finrank Col Ram V of slice
-- statement:
--   The Col construction uses the finrank Col Ram V of slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L310-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L310-L325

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
open Classical

theorem Formalism.L2.Col.finrank_ColRamV_of_slice (hX : X.Ok) (u : Pr.Word) (j : ℕ)
    (σ : (colGSD W Ch u j).Slice (DiaG X.E (Pr.vT u))) :
    finrank X.K (ColRamV W Ch u j) = finrank X.K ((colGSD W Ch u j).restr σ.T).EqFun *
      ∏ P : {P // P ∈ Pr.vT u}, (Nat.card (𝓞 X.E ⧸ P.1.asIdeal)ˣ - 1) := by sorry
