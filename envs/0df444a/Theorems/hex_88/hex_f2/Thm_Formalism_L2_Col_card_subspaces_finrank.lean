-- Prove2me | Theorems.hex_88.hex_f2.Thm_Formalism_L2_Col_card_subspaces_finrank
-- name    : Formalism.L2.Col.card_subspaces_finrank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:49.797357+00:00
-- url     : https://prove2.me/theorems/88f24444-98ac-5ef7-ad4a-1ddfedd075ee
-- title:
--   Col: card subspaces finrank
-- statement:
--   The Col construction uses the card subspaces finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L110-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean#L110-L129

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

theorem Formalism.L2.Col.card_subspaces_finrank (i : ℕ) :
    Nat.card {U : Submodule K V // finrank K U = i} = gaussBin (Fintype.card K) (finrank K V) i := by sorry
