-- Prove2me | Theorems.hex_c3.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lev_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.lev_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:42:25.761836+00:00
-- url     : https://prove2.me/theorems/c378d728-7a91-597c-b0ac-f09d9c7eaeb7
-- title:
--   Genus Gluing: lev le
-- statement:
--   The Genus Gluing construction uses the lev le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L238-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSeg.lean#L238-L244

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

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.lev_le (hp : 0 < X.p) (hG : segG X.TT j ≤ X.G') (i : Fin (2 * segS X.TT j + 1 + 1)) :
    X.p ^ (zS X j - posS X j i).toNat ≤ X.p ^ X.G' := by sorry
