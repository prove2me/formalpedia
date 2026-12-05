-- Prove2me | Theorems.hex_97.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_GE_PowImage_idealPow__comp_cokernel_799600a56b54
-- name    : P2M_GlobalTheory_CompanionTheory_GE_PowImage_idealPow__comp_cokernel_799600a56b54
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:00:29.807211+00:00
-- url     : https://prove2.me/theorems/9740c36e-fa38-55cd-a603-0f30888f3ab7
-- title:
--   P2 M Global Theory Companion Theory GE Pow Image ideal Pow  comp cokernel 799600a56b54: P2 M Global Theory Companion Theory GE Pow Image ideal Pow  comp cokernel 799600a56b54
-- statement:
--   The P2 M Global Theory Companion Theory GE Pow Image ideal Pow  comp cokernel 799600a56b54 construction uses the P2 M Global Theory Companion Theory GE Pow Image ideal Pow  comp cokernel 799600a56b54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSectionIdealPower.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSectionIdealPower.lean#L20-L28

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPower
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PowImage

theorem P2M_GlobalTheory_CompanionTheory_GE_PowImage_idealPow__comp_cokernel_799600a56b54 {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {Z : Scheme.{0}} [Z.Over (Spec (.of A))] {F G : Z.Modules} (g : F ⟶ G) (m : ℕ) :
    idealPowι I F m ≫ g ≫ cokernel.π (idealSumMap G (I ^ m)) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«PowImage».«idealPowι_comp_cokernel» := P2M_GlobalTheory_CompanionTheory_GE_PowImage_idealPow__comp_cokernel_799600a56b54
