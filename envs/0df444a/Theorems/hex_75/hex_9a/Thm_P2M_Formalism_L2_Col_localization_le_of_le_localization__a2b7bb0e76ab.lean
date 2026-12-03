-- Prove2me | Theorems.hex_75.hex_9a.Thm_P2M_Formalism_L2_Col_localization_le_of_le_localization__a2b7bb0e76ab
-- name    : P2M_Formalism_L2_Col_localization_le_of_le_localization__a2b7bb0e76ab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:30:18.23047+00:00
-- url     : https://prove2.me/theorems/759a7e9c-5dc0-5434-a948-728de78b48a6
-- title:
--   P2 M Formalism L2 Col localization le of le localization  a2b7bb0e76ab: P2 M Formalism L2 Col localization le of le localization  a2b7bb0e76ab
-- statement:
--   The P2 M Formalism L2 Col localization le of le localization  a2b7bb0e76ab construction uses the P2 M Formalism L2 Col localization le of le localization  a2b7bb0e76ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L120-L125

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

theorem P2M_Formalism_L2_Col_localization_le_of_le_localization__a2b7bb0e76ab {Q : HeightOneSpectrum (𝓞 E)} {M L : Submodule (𝓞 E) (Sp E n)} (h : M ≤ localization₂ Q.asIdeal L) :
    localization₂ Q.asIdeal M ≤ localization₂ Q.asIdeal L := by sorry

alias «Formalism».«L2».«Col».«localization_le_of_le_localization₃» := P2M_Formalism_L2_Col_localization_le_of_le_localization__a2b7bb0e76ab
