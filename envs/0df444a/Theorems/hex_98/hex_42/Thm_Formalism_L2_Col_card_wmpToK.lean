-- Prove2me | Theorems.hex_98.hex_42.Thm_Formalism_L2_Col_card_wmpToK
-- name    : Formalism.L2.Col.card_wmpToK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:29:58.710904+00:00
-- url     : https://prove2.me/theorems/9842dbcd-02bd-5fad-ae2d-c0cb1dd04775
-- title:
--   Col: card wmp To K
-- statement:
--   The Col construction uses the card wmp To K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L161-L162

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module (𝓞 E) V] [Module (𝓞 E ⧸ P.asIdeal) V]
    [IsScalarTower (𝓞 E) (𝓞 E ⧸ P.asIdeal) V]

theorem Formalism.L2.Col.card_wmpToK (p : Submodule (𝓞 E) V) : Nat.card (wmpToK P p) = Nat.card p := by sorry
