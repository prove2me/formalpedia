-- Prove2me | Theorems.hex_5e.hex_4e.Thm_GlobalTheory_Mum_FibreReg_regular_of_torsion
-- name    : GlobalTheory.Mum.FibreReg.regular_of_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:57.839229+00:00
-- url     : https://prove2.me/theorems/5e4ea52c-def8-585f-9a8c-0a86f12aaac0
-- title:
--   Fibre Reg: regular of torsion
-- statement:
--   The Fibre Reg construction uses the regular of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemNearFibreOfGenericPoint.lean#L49-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemNearFibreOfGenericPoint.lean#L49-L74

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatio
import Definitions.hex_8e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGenerated
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueIsIntegralOfIntegralAtPoints
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_a2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemNearFibreOfGenericPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.FibreReg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [IsLocalRing B] [Module.Flat A B]

theorem GlobalTheory.Mum.FibreReg.regular_of_torsion (c : B) (q : Ideal A) (hq : q = (IsLocalRing.maximalIdeal B).comap (algebraMap A B))
    (hc : ∀ b : B, c * b ∈ q.map (algebraMap A B) → b ∈ q.map (algebraMap A B)) (n : ℕ)
    (N : Type) [AddCommGroup N] [Module A N] [hN : Module.Finite A N] :
    (∀ a ∈ q ^ n, ∀ v : N, a • v = 0) → ∀ z : B ⊗[A] N, c • z = 0 → z = 0 := by sorry
