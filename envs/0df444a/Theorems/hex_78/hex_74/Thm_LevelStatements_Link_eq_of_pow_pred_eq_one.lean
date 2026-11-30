-- Prove2me | Theorems.hex_78.hex_74.Thm_LevelStatements_Link_eq_of_pow_pred_eq_one
-- name    : LevelStatements.Link.eq_of_pow_pred_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:31:32.275962+00:00
-- url     : https://prove2.me/theorems/78743b6c-fc90-484b-b04f-b57e4224eaf5
-- title:
--   Link: eq of pow pred eq one
-- statement:
--   The Link construction uses the eq of pow pred eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PowValMemPrimitiveRoots.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PowValMemPrimitiveRoots.lean#L17-L48

import Mathlib
import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Definitions.hex_ed.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PowValMemPrimitiveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Link
open PowerSeries

theorem LevelStatements.Link.eq_of_pow_pred_eq_one {l : ℕ} [Fact l.Prime] (s : ℕ) (a b : ZMod (l ^ (s + 1)))
    (ha : a ^ (l - 1) = 1) (hb : b ^ (l - 1) = 1) (hab : (l : ZMod (l ^ (s + 1))) ∣ b - a) :
    b = a := by sorry
