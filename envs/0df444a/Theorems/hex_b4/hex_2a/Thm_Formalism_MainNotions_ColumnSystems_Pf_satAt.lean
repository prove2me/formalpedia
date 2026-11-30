-- Prove2me | Theorems.hex_b4.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_satAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.satAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:04.8674+00:00
-- url     : https://prove2.me/theorems/b42a2442-bcdc-5755-b17b-6877134b2403
-- title:
--   Pf: sat At
-- statement:
--   The Pf construction uses the sat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SatBlock.lean#L158-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SatBlock.lean#L158-L158

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
import Definitions.hex_bf.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SatBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.satAt : SatAt := by sorry
