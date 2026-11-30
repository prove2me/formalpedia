-- Prove2me | Theorems.hex_4d.hex_ca.Thm_Formalism_MainNotions_ColumnSystems_Pf_wu_chain
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wu_chain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:46.594626+00:00
-- url     : https://prove2.me/theorems/4dcab661-b319-5c21-8b57-1899311a122d
-- title:
--   Pf: wu chain
-- statement:
--   The Pf construction uses the wu chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean#L137-L144

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.wu_chain {r : ℕ} (lam : Fin r → ℤ) (hlam : Antitone lam) :
    IsChain (wuLL lam) (fun n : Fin (2 * r + 1 + 1) => wuSt lam n.val) := by sorry
