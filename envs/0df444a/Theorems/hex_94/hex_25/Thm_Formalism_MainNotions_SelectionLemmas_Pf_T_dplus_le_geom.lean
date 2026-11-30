-- Prove2me | Theorems.hex_94.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_dplus_le_geom
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.dplus_le_geom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:56.557857+00:00
-- url     : https://prove2.me/theorems/942563ea-ef89-57de-8161-fa55acf49f9a
-- title:
--   T: dplus le geom
-- statement:
--   The T construction uses the dplus le geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L37-L73

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.dplus_le_geom {LL : Letters (Fin N)} {B : Fin N → ℕ} {n0 p : ℕ} (hp : 13 ≤ p)
    (H2 : ∀ i i' : Fin N, i < i' → i'.val < n0 → LL.vec i = LL.vec i' → (p : ℝ) ^ 2 / 5 * (B i : ℝ) ≤ (B i' : ℝ)) :
    ∀ (m : ℕ) (l : Fin N), LL.vec l = true → m ≤ l.val → l.val < n0 →
      (dplus LL B m : ℝ) ≤ 10 / (p : ℝ) ^ 2 * (B l : ℝ) := by sorry
