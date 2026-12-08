-- Prove2me | Theorems.hex_5f.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_LvDat_ioBlock_word
-- name    : Formalism.MainNotions.ColumnSystems.Pf.LvDat.ioBlock_word
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T05:44:55.59484+00:00
-- url     : https://prove2.me/theorems/5fe8318c-b331-549b-8333-886d64ad0cd2
-- title:
--   Lv Dat: io Block word
-- statement:
--   The Lv Dat construction uses the io Block word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCoreDef.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCoreDef.lean#L67-L80

import Definitions.hex_6c.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColGen
import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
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
variable (O : Type) [CommRing O] [IsDomain O] {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.LvDat.ioBlock_word (L : LvDat C0 CE1 CE2 mu X β) (j : Fin (numSeg X.TT))
    (G : MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)) :
    ioBlock (KK O) X.p C0 CE1 CE2 X j (β j) (L.word O j G) = L.head O j (L.lv j) G * L.stdPoly O j := by sorry
