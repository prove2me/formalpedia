-- Prove2me | Theorems.hex_96.hex_4f.Thm_GlobalTheory_Mum_FibreReg_regular_mod_fibre
-- name    : GlobalTheory.Mum.FibreReg.regular_mod_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:34.946841+00:00
-- url     : https://prove2.me/theorems/964fd8cf-3f54-531b-a15a-a47c9f32e1e5
-- title:
--   Fibre Reg: regular mod fibre
-- statement:
--   The Fibre Reg construction uses the regular mod fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemNearFibreOfGenericPoint.lean#L147-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemNearFibreOfGenericPoint.lean#L147-L179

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
variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [Algebra.Smooth A C]

theorem GlobalTheory.Mum.FibreReg.regular_mod_fibre (p₀ p : Ideal C) [p₀.IsPrime] [p.IsPrime]
    (h0 : p₀.comap (algebraMap A C) = p.comap (algebraMap A C))
    (hmin : ∀ P : Ideal C, P.IsPrime → P.comap (algebraMap A C) = p.comap (algebraMap A C) → p₀ ≤ P)
    (c : C) (hc : c ∉ p₀) (b : Localization.AtPrime p)
    (hb : algebraMap C (Localization.AtPrime p) c * b ∈
      (p.comap (algebraMap A C)).map (algebraMap A (Localization.AtPrime p))) :
    b ∈ (p.comap (algebraMap A C)).map (algebraMap A (Localization.AtPrime p)) := by sorry
