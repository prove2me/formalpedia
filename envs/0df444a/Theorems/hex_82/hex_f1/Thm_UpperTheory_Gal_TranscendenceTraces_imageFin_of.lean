-- Prove2me | Theorems.hex_82.hex_f1.Thm_UpperTheory_Gal_TranscendenceTraces_imageFin_of
-- name    : UpperTheory.Gal.TranscendenceTraces.imageFin_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:25:58.95209+00:00
-- url     : https://prove2.me/theorems/82f15630-5f80-5064-b249-cb5c8e581e2b
-- title:
--   Transcendence Traces: image Fin of
-- statement:
--   The Transcendence Traces construction uses the image Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PImageFin.lean#L61-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PImageFin.lean#L61-L96

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_0b.hex_43.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PImageFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
set_option backward.isDefEq.respectTransparency false

theorem UpperTheory.Gal.TranscendenceTraces.imageFin_of :
    ImageOne → ImageFin := by sorry
