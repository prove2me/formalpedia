-- Prove2me | Theorems.hex_4c.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_bergman_nonneg_de13871a8573
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_bergman_nonneg_de13871a8573
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:25:20.475498+00:00
-- url     : https://prove2.me/theorems/4ce69292-97b0-5fbc-b152-662e86a946f8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel bergman nonneg de13871a8573: P2 M Ground Theory Heights  Heights Hilbert Samuel bergman nonneg de13871a8573
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel bergman nonneg de13871a8573 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel bergman nonneg de13871a8573 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/BergmanLerpSelf.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/BergmanLerpSelf.lean#L30-L33

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_98.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsBis
import Definitions.hex_72.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
import Definitions.hex_14.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUniformBergmanBound
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartTaylorCover
import Definitions.hex_3a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexTaylorTwo
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
import Definitions.hex_d9.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_BergmanLerpSelf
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_bergman_nonneg_de13871a8573 {D : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {A : FinHolAtlas D X} {L : HolLineBundle A} (W : Weight L) (dV : SmoothVolume A)
    (V : Submodule ℂ (Fin A.n → X → ℂ)) (n : ℕ) (x : X) : 0 ≤ bergman W dV V n x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«bergman_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_bergman_nonneg_de13871a8573
