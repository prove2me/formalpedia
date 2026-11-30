-- Prove2me | Theorems.hex_c3.hex_6f.Thm_Formalism_MainNotions_LocalTheoryWindows_lenOl_finite
-- name    : Formalism.MainNotions.LocalTheoryWindows.lenOl_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:25:32.435752+00:00
-- url     : https://prove2.me/theorems/c36f53e3-d355-588a-b821-4c4e8ba7b1fb
-- title:
--   Local Theory Windows: len Ol finite
-- statement:
--   The Local Theory Windows construction uses the len Ol finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcIffLocalOfAdmissible.lean#L303-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcIffLocalOfAdmissible.lean#L303-L308

import Mathlib
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_98.hex_e7.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColTwoStep
import Definitions.hex_d2.hex_68.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ArcExp
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalTheoryWindows
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.LocalTheoryWindows.lenOl_finite (P : LocPrime l) (K LL : FinExt l) :
    ∃ k : ℕ, lenOl (P.PD K) (O := ↥(OL LL)) = (k : ℕ∞) := by sorry
