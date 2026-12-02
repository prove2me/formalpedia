-- Prove2me | Theorems.hex_4c.hex_2c.Thm_UpperTheory_Gal_TranscendenceTraces_nwtAgree_of
-- name    : UpperTheory.Gal.TranscendenceTraces.nwtAgree_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:58.954818+00:00
-- url     : https://prove2.me/theorems/4c2c15b9-b029-557f-931e-53e280f39858
-- title:
--   Transcendence Traces: nwt Agree of
-- statement:
--   The Transcendence Traces construction uses the nwt Agree of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PNwtAgree.lean#L5-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PNwtAgree.lean#L5-L59

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_31.hex_e8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PNwtAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.nwtAgree_of :
    NwtOpen → WtUnique → GenBasic → MultBC → NwtAgree := by sorry
