-- Prove2me | Theorems.hex_a8.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockProjectiveLine_minor_mem_d60371fd8fc5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockProjectiveLine_minor_mem_d60371fd8fc5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:11.306278+00:00
-- url     : https://prove2.me/theorems/a8f53127-1908-52d5-8a17-908d8eb80f67
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Projective Line minor mem d60371fd8fc5: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Projective Line minor mem d60371fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Projective Line minor mem d60371fd8fc5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Projective Line minor mem d60371fd8fc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPowerBlock.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPowerBlock.lean#L78-L83

import Mathlib
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter MeasureTheory
noncomputable section
open ProjLine
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockProjectiveLine_minor_mem_d60371fd8fc5 :
    (X ⟨some (), (0 : Fin 2)⟩ * X ⟨none, (1 : Fin 2)⟩ - X ⟨some (), (1 : Fin 2)⟩ * X ⟨none, (0 : Fin 2)⟩ :
      MRing (addIdx (GlobalTheory (Fin 2)) 2)) ∈ mCoordIdeal (addBlock y projectiveLineCoordinates) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockProjectiveLine».«minor_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockProjectiveLine_minor_mem_d60371fd8fc5
