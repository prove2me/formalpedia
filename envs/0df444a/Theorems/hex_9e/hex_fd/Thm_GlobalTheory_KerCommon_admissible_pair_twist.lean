-- Prove2me | Theorems.hex_9e.hex_fd.Thm_GlobalTheory_KerCommon_admissible_pair_twist
-- name    : GlobalTheory.KerCommon.admissible_pair_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:40:54.263481+00:00
-- url     : https://prove2.me/theorems/9efd5972-ad84-5229-8a3c-1c9487233268
-- title:
--   Ker Common: admissible pair twist
-- statement:
--   The Ker Common construction uses the admissible pair twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelFunctionsCommonLinearOperatorOffSplitPrime.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelFunctionsCommonLinearOperatorOffSplitPrime.lean#L65-L71

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_e6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCommonScaleLatticePairsSplitPrimeStatement
import Definitions.hex_e7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommonRepresentativesPeriodLatticeHalvesStatement
import Definitions.hex_92.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelFunctionsCommonLinearOperatorOffSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open Formalism.L2.Th1.H Formalism.L2.KerInert.RepComb
open GlobalTheory GlobalTheory.KerCommon
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.KerCommon.admissible_pair_twist {D : D7} {a b : ℕ} (cl : ℕ) (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E))
    (hA : TaylorLogMetric.admitted D a b N N') (hcl : 0 < cl) (ex : HeightOneSpectrum (𝓞 D.host.E) → ℤ)
    (h01 : ∀ Q, ex Q = 1 ∨ ex Q = 0 ∨ ex Q = -1) (hc : ∀ Q, ex (Formalism.L2.Col.conjPrime₂ Q) = -ex Q) :
    TaylorLogMetric.admitted D a b N (twist₂ N' cl ex) := by sorry
