-- Prove2me | Theorems.hex_49.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCountUp_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restCountUp_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:12:23.076023+00:00
-- url     : https://prove2.me/theorems/496b26d1-fc97-4ca1-a997-6ec8b7719f1d
-- title:
--   Pf: rest Count Up of
-- statement:
--   The Pf construction uses the rest Count Up of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L370-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L370-L378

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

theorem Formalism.MainNotions.ColumnSystems.Pf.restCountUp_of (hCD : ChainDimAt) (hNB : NumBranchAt) (hM : RestMatchUp) : RestCountUp := by sorry
