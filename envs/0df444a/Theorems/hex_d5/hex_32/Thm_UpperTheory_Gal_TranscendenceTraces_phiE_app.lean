-- Prove2me | Theorems.hex_d5.hex_32.Thm_UpperTheory_Gal_TranscendenceTraces_phiE_app
-- name    : UpperTheory.Gal.TranscendenceTraces.phiE_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:28:48.148249+00:00
-- url     : https://prove2.me/theorems/d532c659-1949-5a09-a365-9c1821b12d78
-- title:
--   Transcendence Traces: phi E app
-- statement:
--   The Transcendence Traces construction uses the phi E app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean#L120-L121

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

theorem UpperTheory.Gal.TranscendenceTraces.phiE_app (G : Shv R) (A : Sq p) (a : Sec G A.V) :
    (phiE p G).app A a = phiSec p G A.U (inc p G A.u (Sec.res A.cmp a)) := by sorry
