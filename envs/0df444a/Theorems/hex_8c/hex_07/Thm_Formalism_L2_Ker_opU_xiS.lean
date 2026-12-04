-- Prove2me | Theorems.hex_8c.hex_07.Thm_Formalism_L2_Ker_opU_xiS
-- name    : Formalism.L2.Ker.opU_xiS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:57:26.629205+00:00
-- url     : https://prove2.me/theorems/8c077371-5798-557d-a82d-b2113b95d0bf
-- title:
--   Ker: op U xi S
-- statement:
--   The Ker construction uses the op U xi S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/PeriodLatticeFinitelyGenerated.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/PeriodLatticeFinitelyGenerated.lean#L168-L177

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Finset ℕ}

theorem Formalism.L2.Ker.opU_xiS (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (vol : ℝ) (SA SB : Finset V) (Φ e : V → ℂ) (x z : V) :
    opU H x (xiS H α vol SA SB Φ e) z = ∑ y ∈ SB, (hatS H vol SA Φ y * α y *
      Complex.exp (((-1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I * (altE H x y : ℂ)))) * opU H (x + y) e z := by sorry
