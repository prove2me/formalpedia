-- Prove2me | Theorems.hex_98.hex_86.Thm_Formalism_L2_Ker_KS_kappa_norm
-- name    : Formalism.L2.Ker.KS.kappa_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:42.348884+00:00
-- url     : https://prove2.me/theorems/9886aee9-d1c6-5739-9bbb-9aca9ef0a34e
-- title:
--   KS: kappa norm
-- statement:
--   The KS construction uses the kappa norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LiftOneFormsToCompatibleApply.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LiftOneFormsToCompatibleApply.lean#L68-L76

import Definitions.hex_b0.hex_dc.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapVal
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual)
variable {D : D7}
variable {γ₀ : IsoK D} (k : KapChoice γ₀)

theorem Formalism.L2.Ker.KS.kappa_norm {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) :
    ‖ι k.kappa‖ = ∏ᶠ q : {q : ℕ // q.Prime ∧ SplitK D q}, ‖ι (k.rt q)‖ ^ (-(k.yP q)) := by sorry
