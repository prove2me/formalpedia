-- Prove2me | Theorems.hex_5a.hex_2f.Thm_GlobalTheory_CompanionTheory_GE_Step_Maps_exists_smulHom_eq
-- name    : GlobalTheory.CompanionTheory.GE.Step.Maps.exists_smulHom_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:57:44.022847+00:00
-- url     : https://prove2.me/theorems/5a2f2d0b-0b19-5d47-b653-ff4a9109bc8e
-- title:
--   Maps: exists smul Hom eq
-- statement:
--   The Maps construction uses the exists smul Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealElementMapsClosedSystemDown.lean#L47-L61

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

theorem GlobalTheory.CompanionTheory.GE.Step.Maps.exists_smulHom_eq (P : X.Modules) {a : A} (ha : a ∈ I ^ 1) :
    ∃ m : P ⟶ idealPow I P 1, m ≫ idealPowι I P 1 = GroundTheory.Arith.SchemeCoh.smulHom P (algebraMap A Γ(X, ⊤) a) := by sorry
