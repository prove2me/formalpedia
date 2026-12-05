-- Prove2me | Theorems.hex_49.hex_f1.Thm_GlobalTheory_CompanionTheory_GE_exists_smulHom_eq_comp_idealSumMap
-- name    : GlobalTheory.CompanionTheory.GE.exists_smulHom_eq_comp_idealSumMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:57.029889+00:00
-- url     : https://prove2.me/theorems/49f1b0be-fdf0-5ea9-8c27-ee828c8cbaec
-- title:
--   GE: exists smul Hom eq comp ideal Sum Map
-- statement:
--   The GE construction uses the exists smul Hom eq comp ideal Sum Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L61-L70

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

theorem GlobalTheory.CompanionTheory.GE.exists_smulHom_eq_comp_idealSumMap [X.Over (Spec (.of A))] (F : X.Modules) (J : Ideal A) {a : A}
    (ha : a ∈ J) : ∃ L : F ⟶ (⨁ fun _ : Fin (idealGenNum J) => F),
      GroundTheory.Arith.SchemeCoh.smulHom F (algebraMap A Γ(X, ⊤) a) = L ≫ idealSumMap F J := by sorry
