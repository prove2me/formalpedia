-- Prove2me | Theorems.hex_8d.hex_88.Thm_GlobalTheory_CompanionTheory_GE_pullback_map_smulHom_appTop
-- name    : GlobalTheory.CompanionTheory.GE.pullback_map_smulHom_appTop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:57.290488+00:00
-- url     : https://prove2.me/theorems/8d8822a2-6c6d-52df-8f15-aea89df244f5
-- title:
--   GE: pullback map smul Hom app Top
-- statement:
--   The GE construction uses the pullback map smul Hom app Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L31-L37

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

theorem GlobalTheory.CompanionTheory.GE.pullback_map_smulHom_appTop (φ : Z ⟶ X) (E : X.Modules) (a : Γ(X, ⊤)) :
    (Scheme.Modules.pullback φ).map (GroundTheory.Arith.SchemeCoh.smulHom E a) =
      GroundTheory.Arith.SchemeCoh.smulHom _ (φ.appTop a) := by sorry
