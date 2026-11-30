-- Prove2me | Theorems.hex_5c.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_exists_equiv_of_perm_a993e73ae780
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_exists_equiv_of_perm_a993e73ae780
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:16.540823+00:00
-- url     : https://prove2.me/theorems/5c353995-bd94-562b-bada-6f2865c281a7
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent exists equiv of perm a993e73ae780: P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent exists eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent exists equiv of perm a993e73ae780 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent exists equiv of perm a993e73ae780 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L194-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L194-L218

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_exists_equiv_of_perm_a993e73ae780 {A : Type*} {l₁ l₂ : List A} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁.get i = l₂.get (σ i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagFurtherTerm_independent».«exists_equiv_of_perm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_exists_equiv_of_perm_a993e73ae780
