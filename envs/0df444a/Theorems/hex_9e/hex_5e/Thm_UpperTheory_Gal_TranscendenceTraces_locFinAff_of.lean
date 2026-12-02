-- Prove2me | Theorems.hex_9e.hex_5e.Thm_UpperTheory_Gal_TranscendenceTraces_locFinAff_of
-- name    : UpperTheory.Gal.TranscendenceTraces.locFinAff_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:40:38.924808+00:00
-- url     : https://prove2.me/theorems/9e5e6e2e-a1f0-59fd-97d5-0aafaf3013ad
-- title:
--   Transcendence Traces: loc Fin Aff of
-- statement:
--   The Transcendence Traces construction uses the loc Fin Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PLocFinAff.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PLocFinAff.lean#L8-L42

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
import Definitions.hex_c1.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PLocFinAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
open scoped TensorProduct

theorem UpperTheory.Gal.TranscendenceTraces.locFinAff_of :
    Chart → RingSplit → LocFinAff := by sorry
