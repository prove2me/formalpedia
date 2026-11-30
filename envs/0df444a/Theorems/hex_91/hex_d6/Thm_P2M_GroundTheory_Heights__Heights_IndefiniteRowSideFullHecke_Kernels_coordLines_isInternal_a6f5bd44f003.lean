-- Prove2me | Theorems.hex_91.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLines_isInternal_a6f5bd44f003
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLines_isInternal_a6f5bd44f003
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:26:43.671914+00:00
-- url     : https://prove2.me/theorems/91d69bf1-5d80-4034-926e-8261695119d4
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Lines is Internal a6f5bd44f003: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Lines
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Lines is Internal a6f5bd44f003 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Kernels coord Lines is Internal a6f5bd44f003 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StandardInnerSingleNe.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StandardInnerSingleNe.lean#L27-L36

import Mathlib
import Definitions.hex_19.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Slopes
import Definitions.hex_02.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StandardInnerSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
open NumberField TensorProduct GroundTheory.Heights₂.Heights
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLines_isInternal_a6f5bd44f003 (K : Type*) [Field K] : DirectSum.IsInternal (coordLines K) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Kernels».«coordLines_isInternal» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLines_isInternal_a6f5bd44f003
