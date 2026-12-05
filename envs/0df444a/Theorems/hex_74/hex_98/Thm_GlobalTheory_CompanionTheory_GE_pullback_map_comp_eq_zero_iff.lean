-- Prove2me | Theorems.hex_74.hex_98.Thm_GlobalTheory_CompanionTheory_GE_pullback_map_comp_eq_zero_iff
-- name    : GlobalTheory.CompanionTheory.GE.pullback_map_comp_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:34.120163+00:00
-- url     : https://prove2.me/theorems/74986b33-513b-574b-8002-a6f6e7bf05d7
-- title:
--   GE: pullback map comp eq zero iff
-- statement:
--   The GE construction uses the pullback map comp eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L39-L49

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

theorem GlobalTheory.CompanionTheory.GE.pullback_map_comp_eq_zero_iff (φ : Z ⟶ X) {D E : X.Modules} {Q : Z.Modules} (f : D ⟶ E)
    (q : (Scheme.Modules.pullback φ).obj E ⟶ Q) :
    (Scheme.Modules.pullback φ).map f ≫ q = 0 ↔
      f ≫ (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv E Q q = 0 := by sorry
