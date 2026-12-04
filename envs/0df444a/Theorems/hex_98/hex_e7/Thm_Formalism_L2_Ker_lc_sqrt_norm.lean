-- Prove2me | Theorems.hex_98.hex_e7.Thm_Formalism_L2_Ker_lc_sqrt_norm
-- name    : Formalism.L2.Ker.lc_sqrt_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:01.490164+00:00
-- url     : https://prove2.me/theorems/98e7fc59-cad7-5dd8-8cba-d73eb59b0dcc
-- title:
--   Ker: lc sqrt norm
-- statement:
--   The Ker construction uses the lc sqrt norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L379-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L379-L390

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} (hN : N = n + 1) (l : ι → DomWeight N) (s : ι → DomWeight n)

theorem Formalism.L2.Ker.lc_sqrt_norm (T : ℝ) (hT : 0 < T) (d : ℤ) :
    ((((Units.mk0 ((Real.sqrt T : ℝ) : ℂ) (by exact_mod_cast (Real.sqrt_pos.mpr hT).ne') ^ d : ℂˣ) : ℂ))⁻¹) *
      star ((((Units.mk0 ((Real.sqrt T : ℝ) : ℂ) (by exact_mod_cast (Real.sqrt_pos.mpr hT).ne') ^ d : ℂˣ) : ℂ))⁻¹) =
      ((T ^ (-d) : ℝ) : ℂ) := by sorry
