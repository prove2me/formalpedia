-- Prove2me | Theorems.hex_95.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_num
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chain_num
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:02.423134+00:00
-- url     : https://prove2.me/theorems/95adf4c3-49e6-4bb1-9774-0d0138bfbed8
-- title:
--   Pf: chain num
-- statement:
--   The Pf construction uses the chain num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L183-L190

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.chain_num {B lf θm sx F sA Qm R : ℝ} (h1 : 1 - 3 * B ≤ lf * θm) (hsx : 0 ≤ sx) (hF : 0 ≤ F) (hlf : 0 ≤ lf)
    (hr : θm * sx ≤ Qm * sA) (hQm : 0 ≤ Qm) (hs : lf * (sA * F) ≤ R) : (1 - 3 * B) * (sx * F) ≤ Qm * R := by sorry
