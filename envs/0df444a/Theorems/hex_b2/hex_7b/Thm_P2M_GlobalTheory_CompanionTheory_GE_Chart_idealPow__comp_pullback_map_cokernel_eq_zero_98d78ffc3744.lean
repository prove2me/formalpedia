-- Prove2me | Theorems.hex_b2.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_GE_Chart_idealPow__comp_pullback_map_cokernel_eq_zero_98d78ffc3744
-- name    : P2M_GlobalTheory_CompanionTheory_GE_Chart_idealPow__comp_pullback_map_cokernel_eq_zero_98d78ffc3744
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:21:18.035004+00:00
-- url     : https://prove2.me/theorems/b27bc23f-0f6e-588b-9f92-754d1361d035
-- title:
--   P2 M Global Theory Companion Theory GE Chart ideal Pow  comp pullback map cokernel eq zero 98d78ffc3744: P2 M Global Theory Companion Theory GE Chart ideal Pow  comp pullback map cokernel eq zero 98d7
-- statement:
--   The P2 M Global Theory Companion Theory GE Chart ideal Pow  comp pullback map cokernel eq zero 98d78ffc3744 construction uses the P2 M Global Theory Companion Theory GE Chart ideal Pow  comp pullback map cokernel eq zero 98d78ffc3744 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardSystemAffineSections.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardSystemAffineSections.lean#L18-L36

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ce.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardSystemAffineSections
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Chart
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}

theorem P2M_GlobalTheory_CompanionTheory_GE_Chart_idealPow__comp_pullback_map_cokernel_eq_zero_98d78ffc3744 {A : Type} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] (φ : Z ⟶ X)
    (hφ : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A))) (E : X.Modules) (D : Subobject E) (m : ℕ)
    (hD : powSub I E m ≤ D) :
    idealPowι I ((Scheme.Modules.pullback φ).obj E) m ≫
      (Scheme.Modules.pullback φ).map (cokernel.π D.arrow) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«Chart».«idealPowι_comp_pullback_map_cokernel_eq_zero» := P2M_GlobalTheory_CompanionTheory_GE_Chart_idealPow__comp_pullback_map_cokernel_eq_zero_98d78ffc3744
