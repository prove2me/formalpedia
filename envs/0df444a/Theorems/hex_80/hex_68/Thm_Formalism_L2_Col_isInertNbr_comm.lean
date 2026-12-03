-- Prove2me | Theorems.hex_80.hex_68.Thm_Formalism_L2_Col_isInertNbr_comm
-- name    : Formalism.L2.Col.isInertNbr_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:24.458028+00:00
-- url     : https://prove2.me/theorems/80683bf5-bafe-5ecf-911a-61bd96c0ccf5
-- title:
--   Col: is Inert Nbr comm
-- statement:
--   The Col construction uses the is Inert Nbr comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInert.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInert.lean#L22-L23

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.isInertNbr_comm {P : Ideal (𝓞 E)} {s : List ℕ} {N N' : Submodule (𝓞 E) (Sp E n)} :
    IsInertNbr P s N N' ↔ IsInertNbr P s N' N := by sorry
