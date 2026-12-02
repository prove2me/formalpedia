-- Prove2me | Theorems.hex_94.hex_aa.Thm_UpperTheory_Gal_TranscendenceTraces_nwtOfFlat_of
-- name    : UpperTheory.Gal.TranscendenceTraces.nwtOfFlat_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:21.015154+00:00
-- url     : https://prove2.me/theorems/94aab0e7-db40-56bb-90d5-3cfd1dba9bce
-- title:
--   Transcendence Traces: nwt Of Flat of
-- statement:
--   The Transcendence Traces construction uses the nwt Of Flat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PNwtOfFlat.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PNwtOfFlat.lean#L6-L18

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_15.hex_92.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PNwtOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.nwtOfFlat_of :
    WtFlat → WtUnique → GenBasic → NwtOfFlat := by sorry
