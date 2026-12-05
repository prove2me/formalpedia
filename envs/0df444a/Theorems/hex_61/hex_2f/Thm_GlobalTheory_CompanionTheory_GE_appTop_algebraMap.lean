-- Prove2me | Theorems.hex_61.hex_2f.Thm_GlobalTheory_CompanionTheory_GE_appTop_algebraMap
-- name    : GlobalTheory.CompanionTheory.GE.appTop_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:42.031602+00:00
-- url     : https://prove2.me/theorems/612f3472-91d9-542c-a899-bcb3a758b326
-- title:
--   GE: app Top algebra Map
-- statement:
--   The GE construction uses the app Top algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L53-L59

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

theorem GlobalTheory.CompanionTheory.GE.appTop_algebraMap [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] (φ : Z ⟶ X)
    (hφ : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A))) (a : A) :
    φ.appTop (algebraMap A Γ(X, ⊤) a) = algebraMap A Γ(Z, ⊤) a := by sorry
