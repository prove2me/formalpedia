-- Prove2me | Theorems.hex_4b.hex_d4.Thm_Formalism_MainNotions_UnusedSlot80_BCF_isFrac_OL
-- name    : Formalism.MainNotions.UnusedSlot80.BCF.isFrac_OL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:54:50.416003+00:00
-- url     : https://prove2.me/theorems/4bd4a5da-194e-5b66-97a4-21a012564cd0
-- title:
--   BCF: is Frac OL
-- statement:
--   The BCF construction uses the is Frac OL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IsFracOL.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IsFracOL.lean#L33-L36

import Definitions.hex_e6.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MatOfEquiv
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.UnusedSlot80.BCW
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.UnusedSlot80.BCF.isFrac_OL (LL : FinExt l) : IsFractionRing ↥(OL LL) ↥LL.1 := by sorry
