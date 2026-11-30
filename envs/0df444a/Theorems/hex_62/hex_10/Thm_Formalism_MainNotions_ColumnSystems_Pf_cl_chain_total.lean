-- Prove2me | Theorems.hex_62.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_chain_total
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cl_chain_total
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:47.299649+00:00
-- url     : https://prove2.me/theorems/621094bc-ac84-5ac4-bd4d-8d570a496101
-- title:
--   Pf: cl chain total
-- statement:
--   The Pf construction uses the cl chain total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L650-L670
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L650-L670

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.cl_chain_total {N r : ℕ} {LL : ChainLetters N} {mu mu' : Fin (N + 1) → Fin r → ℤ} (h : IsChain LL mu)
    (h' : IsChain LL mu') (n : Fin (N + 1)) : ∑ i, mu n i = ∑ i, mu' n i := by sorry
