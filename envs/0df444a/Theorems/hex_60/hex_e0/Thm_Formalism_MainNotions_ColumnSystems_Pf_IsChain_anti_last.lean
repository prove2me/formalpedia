-- Prove2me | Theorems.hex_60.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsChain_anti_last
-- name    : Formalism.MainNotions.ColumnSystems.Pf.IsChain.anti_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:33:18.679354+00:00
-- url     : https://prove2.me/theorems/60e06b8e-9e7f-4003-8bb7-2cd7131898ad
-- title:
--   Is Chain: anti last
-- statement:
--   The Is Chain construction uses the anti last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L48-L54

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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

theorem Formalism.MainNotions.ColumnSystems.Pf.IsChain.anti_last {N r : ℕ} {LL : ChainLetters (N + 1)} {ka : Fin (N + 1 + 1) → Fin r → ℤ}
    (h : IsChain LL ka) : Antitone (ka (Fin.last (N + 1))) := by sorry
