-- Prove2me | Theorems.hex_a6.hex_df.Thm_UpperTheory_Gal_TranscendenceTraces_wtVanish_of
-- name    : UpperTheory.Gal.TranscendenceTraces.wtVanish_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:58.760814+00:00
-- url     : https://prove2.me/theorems/a6df8a7f-732f-51b5-a367-01db3f1da6cf
-- title:
--   Transcendence Traces: wt Vanish of
-- statement:
--   The Transcendence Traces construction uses the wt Vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PWtVanish.lean#L6-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PWtVanish.lean#L6-L84

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_1b.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PWtVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.wtVanish_of :
    Isolate → WtPt → PtEx → PtLift → FibFin → WtVanish := by sorry
