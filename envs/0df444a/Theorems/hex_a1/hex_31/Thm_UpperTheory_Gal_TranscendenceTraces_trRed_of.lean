-- Prove2me | Theorems.hex_a1.hex_31.Thm_UpperTheory_Gal_TranscendenceTraces_trRed_of
-- name    : UpperTheory.Gal.TranscendenceTraces.trRed_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:21.45592+00:00
-- url     : https://prove2.me/theorems/a131dd27-a5b5-520f-ab58-89b2105a15c5
-- title:
--   Transcendence Traces: tr Red of
-- statement:
--   The Transcendence Traces construction uses the tr Red of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrRed.lean#L7-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrRed.lean#L7-L59

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_db.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpecStatement
import Definitions.hex_29.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PTrRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.trRed_of :
    GlobalTheory.EtC.A8 → TrChar → TrSum → OpEq → FamSemi → RedZero → RpBasic → RpOp → PtInj → FibFin → TrRed := by sorry
