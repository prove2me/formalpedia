-- Prove2me | Theorems.hex_52.hex_45.Thm_GlobalTheory_CuspCoef_torusElt_const_mem_center
-- name    : GlobalTheory.CuspCoef.torusElt_const_mem_center
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:37:49.861674+00:00
-- url     : https://prove2.me/theorems/5245b771-4a6f-51e1-8fff-6c947bc5916f
-- title:
--   Cusp Coef: torus Elt const mem center
-- statement:
--   The Cusp Coef construction uses the torus Elt const mem center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L175-L180

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CuspCoef.torusElt_const_mem_center {N : ℕ} (ϖ : kˣ) (c : ℤ) :
    GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (fun _ => c) ∈ Subgroup.center (GL (Fin N) k) := by sorry
