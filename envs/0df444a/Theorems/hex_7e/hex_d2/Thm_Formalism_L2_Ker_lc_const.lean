-- Prove2me | Theorems.hex_7e.hex_d2.Thm_Formalism_L2_Ker_lc_const
-- name    : Formalism.L2.Ker.lc_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:21:28.579483+00:00
-- url     : https://prove2.me/theorems/7ed2da69-62b4-5ecc-9a6b-b71c8ae3ece4
-- title:
--   Ker: lc const
-- statement:
--   The Ker construction uses the lc const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L232-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L232-L264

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
open Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)

theorem Formalism.L2.Ker.lc_const (hI : Br.Interlace hN l s) (hS : SameShift l s) :
    lcA hN l s ^ 2 * lcB hN l s = ((cBr hN l s : ℤ) : ℝ) ^ 2 * kapBr ℝ hN l s *
      ((fockF (extremal ℂ n s) (extremal ℂ n s)).re / (fockF (extremal ℂ N l) (extremal ℂ N l)).re) := by sorry
