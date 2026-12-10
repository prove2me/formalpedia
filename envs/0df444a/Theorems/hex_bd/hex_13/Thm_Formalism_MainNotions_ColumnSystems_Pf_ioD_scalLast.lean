-- Prove2me | Theorems.hex_bd.hex_13.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_scalLast
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioD_scalLast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:39:29.454804+00:00
-- url     : https://prove2.me/theorems/bd13b653-3164-5c76-8aa9-5c91314dde72
-- title:
--   Pf: io D scal Last
-- statement:
--   The Pf construction uses the io D scal Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L29-L36

import Definitions.hex_30.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoBlockNeZero
import Definitions.hex_78.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDScalLast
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
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] (β : GlobalTheory X) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.ioD_scalLast (bb : Bool) :
    ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X (Sum.inr (Fin.last (BDk C0 CE1 CE2 mu X β j).T.t, bb))) =
      MvPolynomial.X ((topEnd X j, !bb), 0) := by sorry
