-- Prove2me | Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CompanionTheory_GE_FormalShift_mem_formalK_of_factor
-- name    : GlobalTheory.CompanionTheory.GE.FormalShift.mem_formalK_of_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:21:53.488471+00:00
-- url     : https://prove2.me/theorems/4b3b5d37-283d-5d0c-827a-d6052c8b41c3
-- title:
--   Formal Shift: mem formal K of factor
-- statement:
--   The Formal Shift construction uses the mem formal K of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardIdealPowerShift.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardIdealPowerShift.lean#L61-L70

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_6f.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatibleStatement
import Definitions.hex_8c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineRestrictionFunctionsNaturalityStatement
import Definitions.hex_85.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardIdealPowerShift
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.FormalShift
attribute [local instance] algebraOfOver

theorem GlobalTheory.CompanionTheory.GE.FormalShift.mem_formalK_of_factor {B : Type} [CommRing B] [IsNoetherianRing B] (J : Ideal B)
    {Y : Scheme.{0}} [Y.Over (Spec (.of B))] {P F : Y.Modules} (f : P ⟶ F) (k : ℕ)
    (g : P ⟶ idealPow J F (k + 1)) (hg : g ≫ idealPowι J F (k + 1) = f) (p : Γ(P, ⊤)) :
    (Sheaf.H.equiv₀ (modulesAb F) isTerminalTop).symm (f.app ⊤ p) ∈ formalK J F 0 k := by sorry
