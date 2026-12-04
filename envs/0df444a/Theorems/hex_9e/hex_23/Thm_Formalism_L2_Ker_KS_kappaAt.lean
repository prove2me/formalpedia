-- Prove2me | Theorems.hex_9e.hex_23.Thm_Formalism_L2_Ker_KS_kappaAt
-- name    : Formalism.L2.Ker.KS.kappaAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:20.676633+00:00
-- url     : https://prove2.me/theorems/9e23c6e9-f44e-55f7-9e66-d935c8cd244c
-- title:
--   KS: kappa At
-- statement:
--   The KS construction uses the kappa At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapAll.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapAll.lean#L20-L22

import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Definitions.hex_c8.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapNon
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (IsSelfDual)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)

theorem Formalism.L2.Ker.KS.kappaAt (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) :
    B.KappaAt p ι := by sorry
