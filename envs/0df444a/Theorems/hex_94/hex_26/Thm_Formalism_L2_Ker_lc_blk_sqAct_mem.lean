-- Prove2me | Theorems.hex_94.hex_26.Thm_Formalism_L2_Ker_lc_blk_sqAct_mem
-- name    : Formalism.L2.Ker.lc_blk_sqAct_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:37:23.313757+00:00
-- url     : https://prove2.me/theorems/9426d276-60bd-571b-a0de-b18b43eee995
-- title:
--   Ker: lc blk sq Act mem
-- statement:
--   The Ker construction uses the lc blk sq Act mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L371-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L371-L377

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

theorem Formalism.L2.Ker.lc_blk_sqAct_mem {k : ℕ} (m : ι → DomWeight k) (g : ι → GL (Fin k) ℂ) (p : MvPolynomial (ι × Fin k × Fin k) ℂ)
    (hp : p ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan m) : Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => sqAct ℂ k (m τ) (g τ)) p ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan m := by sorry
