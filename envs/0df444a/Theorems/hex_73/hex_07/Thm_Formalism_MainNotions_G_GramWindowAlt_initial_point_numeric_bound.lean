-- Prove2me | Theorems.hex_73.hex_07.Thm_Formalism_MainNotions_G_GramWindowAlt_initial_point_numeric_bound
-- name    : Formalism.MainNotions.G.GramWindowAlt.initial_point_numeric_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:10:30.080352+00:00
-- url     : https://prove2.me/theorems/73079a84-7a3b-5f45-873c-db1aaccb494d
-- title:
--   Gram Window Alt: initial point numeric bound
-- statement:
--   The Gram Window Alt construction uses the initial point numeric bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L69-L77

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.GramWindowAlt.initial_point_numeric_bound (t s r L lam : ℝ) (ht0 : 0 ≤ t) (hts : t ≤ s) (hr4 : 4 ≤ r) (hL : L ≤ 2 * lam)
    (hlam : 0 ≤ lam) : ((t + 1) * (r + 1) + ((2 * s + 1 + 1) * r + (t + 1) * 2)) * L + L ≤ 3 * (s + 2) * r ^ 2 * lam := by sorry
