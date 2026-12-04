-- Prove2me | Theorems.hex_63.hex_b4.Thm_Formalism_L2_Ker_KS_supp_finite
-- name    : Formalism.L2.Ker.KS.supp_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:26:28.481684+00:00
-- url     : https://prove2.me/theorems/63b43280-907b-54ca-83dc-a424476a2733
-- title:
--   KS: supp finite
-- statement:
--   The KS construction uses the supp finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LiftOneFormsToCompatibleApply.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LiftOneFormsToCompatibleApply.lean#L61-L66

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

theorem Formalism.L2.Ker.KS.supp_finite : (Function.mulSupport fun q : {q : ℕ // q.Prime ∧ SplitK D q} => k.rt q ^ (-(k.yP q))).Finite := by sorry
