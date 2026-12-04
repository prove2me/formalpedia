-- Prove2me | Theorems.hex_ad.hex_e5.Thm_Formalism_L2_Ker_lc_sqAct_smul
-- name    : Formalism.L2.Ker.lc_sqAct_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:33:58.287417+00:00
-- url     : https://prove2.me/theorems/ade501c5-e264-5747-b3c9-d9e36d7bfcb9
-- title:
--   Ker: lc sq Act smul
-- statement:
--   The Ker construction uses the lc sq Act smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L321-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L321-L324

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)

theorem Formalism.L2.Ker.lc_sqAct_smul {k : ℕ} (m : DomWeight k) (g : GL (Fin k) ℂ) (c : ℂ) (f : MvPolynomial (Fin k × Fin k) ℂ) :
    sqAct ℂ k m g (c • f) = c • sqAct ℂ k m g f := by sorry
