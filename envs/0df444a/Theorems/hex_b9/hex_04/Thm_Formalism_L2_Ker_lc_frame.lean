-- Prove2me | Theorems.hex_b9.hex_04.Thm_Formalism_L2_Ker_lc_frame
-- name    : Formalism.L2.Ker.lc_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:34.199204+00:00
-- url     : https://prove2.me/theorems/b904b9d1-9cf7-5880-8379-1b9eba3c2f72
-- title:
--   Ker: lc frame
-- statement:
--   The Ker construction uses the lc frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L344-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L344-L364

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

theorem Formalism.L2.Ker.lc_frame (hI : ∀ τ, Br.Interlace hN (l τ) (s τ)) (hS : ∀ τ, SameShift (l τ) (s τ)) (g : ι → GL (Fin n) ℂ)
    (a : ℂˣ) (p : MvPolynomial (ι × Fin N × Fin N) ℂ) :
    Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => sqAct ℂ n (s τ) (g τ)) (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(brOne ℂ hN (l τ) (s τ))) p) =
      (∏ τ, (((a ^ Formalism.MainNotions.PrimeDegreeVariant.degZ (l τ) (s τ) : ℂˣ) : ℂ))⁻¹) •
        Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(brOne ℂ hN (l τ) (s τ)))
          (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => sqAct ℂ N (l τ) (Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ n N hN.symm (g τ) * Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ N a)) p) := by sorry
