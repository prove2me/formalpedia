-- Prove2me | Theorems.hex_ae.hex_40.Thm_Formalism_MainNotions_ColumnSystems_Pf_antitone_of_adj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.antitone_of_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:32:14.067423+00:00
-- url     : https://prove2.me/theorems/ae4076a1-050e-4f51-9e04-ea72ea881830
-- title:
--   Pf: antitone of adj
-- statement:
--   The Pf construction uses the antitone of adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L35-L40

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

theorem Formalism.MainNotions.ColumnSystems.Pf.antitone_of_adj {r : ℕ} {f : Fin r → ℤ} (h : ∀ i j : Fin r, i.val + 1 = j.val → f j ≤ f i) : Antitone f := by sorry
