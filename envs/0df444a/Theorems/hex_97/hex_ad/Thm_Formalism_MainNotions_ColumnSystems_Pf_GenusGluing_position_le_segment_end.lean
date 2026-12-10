-- Prove2me | Theorems.hex_97.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_position_le_segment_end
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.position_le_segment_end
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:44:29.818147+00:00
-- url     : https://prove2.me/theorems/97ad3c35-5b2f-50d8-98fa-02ad3fef0273
-- title:
--   Genus Gluing: position le segment end
-- statement:
--   The Genus Gluing construction uses the position le segment end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L39-L46

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.position_le_segment_end (i : Fin (2 * segS X.TT j + 1 + 1)) : posS X j i ≤ zS X j := by sorry
