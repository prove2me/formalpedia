-- Prove2me | Theorems.hex_78.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_DefectSymm_hypotheses_inhabited_3f2a438095c0
-- name    : P2M_GroundTheory_Heights__Heights_DefectSymm_hypotheses_inhabited_3f2a438095c0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:53:57.2517+00:00
-- url     : https://prove2.me/theorems/78a4f71a-9858-4bbb-81ea-4e3e6d8bd53f
-- title:
--   P2 M Ground Theory Heights  Heights Defect Symm hypotheses inhabited 3f2a438095c0: P2 M Ground Theory Heights  Heights Defect Symm hypotheses inhabited 3f2a438095c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Defect Symm hypotheses inhabited 3f2a438095c0 construction uses the P2 M Ground Theory Heights  Heights Defect Symm hypotheses inhabited 3f2a438095c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsMahler.lean#L349-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsMahler.lean#L349-L354

import Mathlib
import Definitions.hex_2d.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_MahlerSectionBasic
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_0a.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsMahler
import Theorems.hex_de.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBaseChange_hypotheses_inhabited_d4e9bb785044
import Theorems.hex_01.hex_26.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSectionVertical_hypotheses_inhabited_25f0794614ab
import Theorems.hex_e1.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_hypotheses_inhabited_b7e6b352f62b
import Theorems.hex_83.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSwap_hypotheses_inhabited_286c010aa601
import Theorems.hex_08.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_hypotheses_inhabited_32f5e648d58c
import Theorems.hex_dd.hex_30.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightMul_hypotheses_inhabited_0cc03fe7f1d0
import Theorems.hex_94.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecursion_hypotheses_inhabited_a59b12a05d49
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_hypotheses_inhabited_a1fb323fc42c
import Theorems.hex_0c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_GreenSymmetry_hypotheses_inhabited_2fbf7471ddd6
import Theorems.hex_15.hex_33.Thm_P2M_GroundTheory_Heights__Heights_MahlerMul_hypotheses_inhabited_95e2ae5d82a5
import Theorems.hex_2a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_MahlerSection_hypotheses_inhabited_066629c10381
import Theorems.hex_b9.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_SphereMeanLinear_hypotheses_inhabited_1fdf021d66be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix
noncomputable section
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_DefectSymm_hypotheses_inhabited_3f2a438095c0 :
    IsChowCycleData (Finsupp.single (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)) 1) 1 1 LineChowForm.D2 ∧
      IsAdmissible (Finsupp.single (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)) 1) (MahlerInhabit.coord 0) ∧ IsAdmissible (Finsupp.single (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)) 1) (MahlerInhabit.coord 1) ∧
      IsAdmissible (cycleSection (Finsupp.single (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)) 1) (MahlerInhabit.coord 0)) (MahlerInhabit.coord 1) ∧
      IsAdmissible (cycleSection (Finsupp.single (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)) 1) (MahlerInhabit.coord 1)) (MahlerInhabit.coord 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DefectSymm».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_DefectSymm_hypotheses_inhabited_3f2a438095c0
