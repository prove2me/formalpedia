-- Prove2me | Theorems.hex_82.hex_4a.Thm_UpperTheory_V_Af_Tw_frobSplit
-- name    : UpperTheory.V.Af.Tw.frobSplit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:38:18.307676+00:00
-- url     : https://prove2.me/theorems/824a31ad-fa1d-50fc-8a48-31c73f18b0df
-- title:
--   Tw: frob Split
-- statement:
--   The Tw construction uses the frob Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/FrobSplit.lean#L74-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/FrobSplit.lean#L74-L118

import Definitions.hex_f5.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
import Definitions.hex_8c.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_FrobSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial UpperTheory.V.Af UpperTheory.V.Af.Tw

theorem UpperTheory.V.Af.Tw.frobSplit :
    UpperTheory.V.Af.Tw.FrobSplit := by sorry
