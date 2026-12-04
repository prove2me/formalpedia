-- Prove2me | Theorems.hex_63.hex_23.Thm_Formalism_L2_Ker_lc_frame_one
-- name    : Formalism.L2.Ker.lc_frame_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:40.702432+00:00
-- url     : https://prove2.me/theorems/63235f58-d24e-5310-be36-0bcd95c5929d
-- title:
--   Ker: lc frame one
-- statement:
--   The Ker construction uses the lc frame one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L326-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L326-L330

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

theorem Formalism.L2.Ker.lc_frame_one (hI : Br.Interlace hN l s) (hS : SameShift l s) (g : GL (Fin n) ℂ) (a : ℂˣ)
    (f : MvPolynomial (Fin N × Fin N) ℂ) :
    sqAct ℂ n s g (brOne ℂ hN l s f) = (((a ^ Formalism.MainNotions.PrimeDegreeVariant.degZ l s : ℂˣ) : ℂ))⁻¹ •
      brOne ℂ hN l s (sqAct ℂ N l (Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ n N hN.symm g * Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ N a) f) := by sorry
