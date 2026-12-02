-- Prove2me | Theorems.hex_6b.hex_96.Thm_UpperTheory_Gal_TranscendenceTraces_phiE_of
-- name    : UpperTheory.Gal.TranscendenceTraces.phiE_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:28:48.332157+00:00
-- url     : https://prove2.me/theorems/6b9646da-9b05-5746-a36f-93517ace2914
-- title:
--   Transcendence Traces: phi E of
-- statement:
--   The Transcendence Traces construction uses the phi E of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean#L123-L126

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_59.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)

theorem UpperTheory.Gal.TranscendenceTraces.phiE_of (G : Shv R) {U : Scheme.{0}} (u : U ⟶ S) (a : Sec G (pullback p u)) :
    (phiE p G).app (Sq.of p u) a = phiSec p G U (inc p G u a) := by sorry
