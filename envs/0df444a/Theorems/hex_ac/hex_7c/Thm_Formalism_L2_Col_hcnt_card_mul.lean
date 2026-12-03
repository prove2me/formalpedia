-- Prove2me | Theorems.hex_ac.hex_7c.Thm_Formalism_L2_Col_hcnt_card_mul
-- name    : Formalism.L2.Col.hcnt_card_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:54.905488+00:00
-- url     : https://prove2.me/theorems/ac7c5858-de01-5a66-aa9b-856f0bea40ad
-- title:
--   Col: hcnt card mul
-- statement:
--   The Col construction uses the hcnt card mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L80-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L80-L98

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

theorem Formalism.L2.Col.hcnt_card_mul (i : ℕ) (hi : i ≤ finrank K V) :
    Nat.card {U : Submodule K V // finrank K U = i} *
        ∏ j : Fin i, (Fintype.card K ^ i - Fintype.card K ^ (j : ℕ)) =
      ∏ j : Fin i, (Fintype.card K ^ finrank K V - Fintype.card K ^ (j : ℕ)) := by sorry
