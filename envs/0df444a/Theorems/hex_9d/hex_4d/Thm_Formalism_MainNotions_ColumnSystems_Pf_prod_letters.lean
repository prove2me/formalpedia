-- Prove2me | Theorems.hex_9d.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_letters
-- name    : Formalism.MainNotions.ColumnSystems.Pf.prod_letters
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:11.425246+00:00
-- url     : https://prove2.me/theorems/9d4d83e6-fc99-5ad7-adbe-b5449c773a38
-- title:
--   Pf: prod letters
-- statement:
--   The Pf construction uses the prod letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L67-L74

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

theorem Formalism.MainNotions.ColumnSystems.Pf.prod_letters {n' : ℕ} (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (f g : Fin n' → ℝ) :
    ∏ j, (f (segStart TT j) * ((∏ i, g (segPos TT j i) * f (segPos TT j i)) * g (segNext TT j))) =
      ∏ s ∈ TT, f s * g s := by sorry
