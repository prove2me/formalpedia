-- Prove2me | Theorems.hex_b0.hex_41.Thm_Formalism_L2_Ker_lc_nfAll_smul
-- name    : Formalism.L2.Ker.lc_nfAll_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:34.445484+00:00
-- url     : https://prove2.me/theorems/b0414bb6-3406-53f6-ab03-e7cecf7a2fb2
-- title:
--   Ker: lc nf All smul
-- statement:
--   The Ker construction uses the lc nf All smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L366-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L366-L369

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

theorem Formalism.L2.Ker.lc_nfAll_smul {k : ℕ} (m : ι → DomWeight k) (c : ℂ) (q : MvPolynomial (ι × Fin k × Fin k) ℂ) :
    Formalism.MainNotions.product_first_zeroth_parts.nfAll m (c • q) (c • q) = (c * star c) * Formalism.MainNotions.product_first_zeroth_parts.nfAll m q q := by sorry
