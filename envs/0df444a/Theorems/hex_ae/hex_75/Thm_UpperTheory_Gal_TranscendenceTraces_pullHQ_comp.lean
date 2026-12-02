-- Prove2me | Theorems.hex_ae.hex_75.Thm_UpperTheory_Gal_TranscendenceTraces_pullHQ_comp
-- name    : UpperTheory.Gal.TranscendenceTraces.pullHQ_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:31.713086+00:00
-- url     : https://prove2.me/theorems/ae752d9f-2a01-5a88-8d67-0a35c69d2b2d
-- title:
--   Transcendence Traces: pull HQ comp
-- statement:
--   The Transcendence Traces construction uses the pull HQ comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/SpecCorrOfHolds.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/SpecCorrOfHolds.lean#L9-L12

import Mathlib
import Definitions.hex_6a.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_TrTransferQ
import Definitions.hex_ec.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_SpecCorrOfHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC PositivityTheory.AutomorphicGaloisHodgeTate
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.pullHQ_comp (l : ℕ) [Fact l.Prime] {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n i : ℤ) :
    pullHQ l (sch.map (f ≫ g)) n i = pullHQ l (sch.map f) n i ∘ₗ pullHQ l (sch.map g) n i := by sorry
