-- Prove2me | Theorems.hex_64.hex_77.Thm_Formalism_MainNotions_N_Ln03_local_corollary_of_de_rham
-- name    : Formalism.MainNotions.N.Ln03.local_corollary_of_de_rham
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:53:59.614877+00:00
-- url     : https://prove2.me/theorems/6477befd-198f-5ae6-b2f7-2c05836925ab
-- title:
--   Ln03: local corollary of de rham
-- statement:
--   The Ln03 construction uses the local corollary of de rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryConstant.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryConstant.lean#L11-L31

import Definitions.hex_3e.hex_6a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfInputs
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.N.Ln03.local_corollary_of_de_rham (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (CR E1 E2 : ℝ) (hE1 : E1 = 800) (hE2 : localCorollaryConstant ≤ E2)
    (hDdR : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l), CaseA K LL →
      Formalism.MainNotions.TruncatedSeriesCountingBounds.DdREqDcris ((D.loc l).PD K) ↥LL.1)
    (h9 : Formalism.MainNotions.LocalSituation.adm9 D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (hUG : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL), 5 ≤ l →
      ∃ e, UnitGen ((HW l).W K 1 LL h.2.2) e) :
    Stmt D HW F Cm CR E1 E2 := by sorry
