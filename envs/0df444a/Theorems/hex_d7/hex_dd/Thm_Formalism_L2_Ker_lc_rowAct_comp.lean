-- Prove2me | Theorems.hex_d7.hex_dd.Thm_Formalism_L2_Ker_lc_rowAct_comp
-- name    : Formalism.L2.Ker.lc_rowAct_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:34.538744+00:00
-- url     : https://prove2.me/theorems/d7dd82ab-34a3-5e6c-9a1b-d27537e359a5
-- title:
--   Ker: lc row Act comp
-- statement:
--   The Ker construction uses the lc row Act comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L312-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L312-L314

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

theorem Formalism.L2.Ker.lc_rowAct_comp {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) (p : MvPolynomial (Fin k × Fin k) ℂ) :
    rowAct ℂ B (rowAct ℂ A p) = rowAct ℂ (A * B) p := by sorry
