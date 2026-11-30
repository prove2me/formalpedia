-- Prove2me | Theorems.hex_a1.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_cn_cnt_dens_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_cnt_dens_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:13.358489+00:00
-- url     : https://prove2.me/theorems/a129af8c-39b3-5054-8f25-020f2490777e
-- title:
--   Levi Coordinates: cn cnt dens le
-- statement:
--   The Levi Coordinates construction uses the cn cnt dens le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L95-L101

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal

theorem Formalism.MainNotions.LeviCoordinates.cn_cnt_dens_le {a : ℕ} (j : Fin a → ℕ) (n0 f n q : ℕ) (de : ℝ) (hn : n0 + 2 * ∑ x, j x = n) (hq : ∑ x, j x ≤ q)
    (hde : 0 ≤ de) (hsm : de * q * n * f ≤ 1 / 100) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    cn_cnt j n0 f de t * cn_dens j n0 f t ≤ 2 := by sorry
