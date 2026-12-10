-- Prove2me | Theorems.hex_c8.hex_f9.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_topOdd_ne_end
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.topOdd_ne_end
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:42:31.750287+00:00
-- url     : https://prove2.me/theorems/c8f94bb0-4740-5ea6-b5b0-2fc4f1db8c67
-- title:
--   Genus Gluing: top Odd ne end
-- statement:
--   The Genus Gluing construction uses the top Odd ne end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L137-L142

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

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.topOdd_ne_end (i : Fin (segS X.TT j)) (j' : Fin (numSeg X.TT)) : topOdd X j i ≠ topEnd X j' := by sorry
