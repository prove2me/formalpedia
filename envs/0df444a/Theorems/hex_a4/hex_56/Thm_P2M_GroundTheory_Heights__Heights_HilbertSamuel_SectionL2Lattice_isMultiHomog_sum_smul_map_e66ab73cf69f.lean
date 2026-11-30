-- Prove2me | Theorems.hex_a4.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_isMultiHomog_sum_smul_map_e66ab73cf69f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_isMultiHomog_sum_smul_map_e66ab73cf69f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:03.434436+00:00
-- url     : https://prove2.me/theorems/a456b5f7-3bb7-5164-8203-e24cecdaeeee
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice is Multi Homog sum smul map e66ab73cf69f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice is Multi Homog sum
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice is Multi Homog sum smul map e66ab73cf69f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice is Multi Homog sum smul map e66ab73cf69f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsMultiHomogSumSmulMap.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsMultiHomogSumSmulMap.lean#L33-L38

import Mathlib
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_7e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealFormsOnPoints
import Definitions.hex_7d.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntConst
import Definitions.hex_a3.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsMultiHomogSumSmulMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionL2Lattice
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_isMultiHomog_sum_smul_map_e66ab73cf69f {r : ℕ} {e : K → ℕ} {g : Fin r → MRing ι} (hg : ∀ i, IsMultiHomog (g i) e)
    (c : Fin r → ℂ) : IsMultiHomog (∑ i, c i • map (Int.castRingHom ℂ) (g i)) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionL2Lattice».«isMultiHomog_sum_smul_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_isMultiHomog_sum_smul_map_e66ab73cf69f
