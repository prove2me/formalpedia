-- Prove2me | Theorems.hex_bb.hex_68.Thm_GlobalTheory_CompanionTheory_GE_Step_Maps_mapsDown_toFunctions
-- name    : GlobalTheory.CompanionTheory.GE.Step.Maps.mapsDown_toFunctions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:57:39.624702+00:00
-- url     : https://prove2.me/theorems/bb688a02-43f0-5479-8ef8-9d00a34b3121
-- title:
--   Maps: maps Down to Functions
-- statement:
--   The Maps construction uses the maps Down to Functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L73-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L73-L103

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_2e.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step GlobalTheory.CompanionTheory.GE.Step.Maps
attribute [local instance] algebraOfOver
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
  [X.Over (Spec (.of A))]

theorem GlobalTheory.CompanionTheory.GE.Step.Maps.mapsDown_toFunctions {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] {P : X.Modules} (_ : P.IsQuasicoherent)
    (S : ℕ → Subobject P) (hS : ClosedSys I P S) (a : A) (ha : a ∈ I) :
    MapsDown S (toFunctions (X := X) (A := A) ⊤ a) := by sorry
