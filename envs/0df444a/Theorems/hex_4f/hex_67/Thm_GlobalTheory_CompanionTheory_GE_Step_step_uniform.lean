-- Prove2me | Theorems.hex_4f.hex_67.Thm_GlobalTheory_CompanionTheory_GE_Step_step_uniform
-- name    : GlobalTheory.CompanionTheory.GE.Step.step_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:11.526393+00:00
-- url     : https://prove2.me/theorems/4f6771ae-8c5e-51e2-8978-eaabcd5c2567
-- title:
--   Step: step uniform
-- statement:
--   The Step construction uses the step uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AmpleTwistedSectionsApproximation.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AmpleTwistedSectionsApproximation.lean#L20-L41

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_41.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDownStatement
import Definitions.hex_be.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedClosedSystemCoherentStatement
import Definitions.hex_8a.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGeneratorsStatement
import Definitions.hex_aa.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreVanishingFirstCohomologyStatement
import Definitions.hex_72.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingBaseOfVanishingCohomologyStatement
import Definitions.hex_c2.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedGradedGenerationGlobalSectionsStatement
import Definitions.hex_3e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingInductiveSuccessiveApproximationStatement
import Definitions.hex_68.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistedSectionsApproximation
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step

theorem GlobalTheory.CompanionTheory.GE.Step.step_uniform : UniformGen → ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {P : X.Modules}, IsCoherent P → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∃ n₁ : ℤ, ∀ n, n₁ ≤ n → ∀ e, ∀ x ∈ twSecs H n (S e), ∃ y ∈ twSecs H n (S (e + 1)), x - y ∈ twPow I H n P (e + 1) := by sorry
