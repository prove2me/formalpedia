-- Prove2me | Theorems.hex_6e.hex_3f.Thm_Formalism_L2_Col_wmp_relIndex_dual
-- name    : Formalism.L2.Col.wmp_relIndex_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:30:09.945913+00:00
-- url     : https://prove2.me/theorems/6e3fc31d-9d69-5e2e-921c-ca620383f20a
-- title:
--   Col: wmp rel Index dual
-- statement:
--   The Col construction uses the wmp rel Index dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L35-L40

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.wmp_relIndex_dual {L M : Submodule (𝓞 E) (Sp E n)} (hLM : L ≤ M) (hM : M.FG)
    (hL : Submodule.span E (L : Set (Sp E n)) = ⊤) :
    (dual (hStd E n) M).toAddSubgroup.relIndex (dual (hStd E n) L).toAddSubgroup =
      L.toAddSubgroup.relIndex M.toAddSubgroup := by sorry
