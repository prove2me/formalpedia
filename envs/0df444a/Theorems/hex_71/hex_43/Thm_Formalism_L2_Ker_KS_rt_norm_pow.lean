-- Prove2me | Theorems.hex_71.hex_43.Thm_Formalism_L2_Ker_KS_rt_norm_pow
-- name    : Formalism.L2.Ker.KS.rt_norm_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:26.276504+00:00
-- url     : https://prove2.me/theorems/71437c3d-9973-5199-8dc8-29e0327f0569
-- title:
--   KS: rt norm pow
-- statement:
--   The KS construction uses the rt norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LiftOneFormsToCompatibleApply.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LiftOneFormsToCompatibleApply.lean#L45-L48

import Definitions.hex_b0.hex_dc.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapVal
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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

theorem Formalism.L2.Ker.KS.rt_norm_pow {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (q : ℕ) (hq : q.Prime) (hs : SplitK D q) :
    ‖ι (k.rt q)‖ ^ (2 * classNumber D.host.K) =
      ‖f1 ι ((k.pi q : 𝓞 D.host.K) : D.host.K)‖ / ‖f2 ι ((k.pi q : 𝓞 D.host.K) : D.host.K)‖ := by sorry
