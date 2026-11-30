-- Prove2me | Theorems.hex_85.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_lamK_mem_b9bbafc857a5
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_lamK_mem_b9bbafc857a5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:46:40.99022+00:00
-- url     : https://prove2.me/theorems/8510a5b5-6873-5600-87de-1a5603c0b0d9
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B lam K mem b9bbafc857a5: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B lam K mem b9bbafc857a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B lam K mem b9bbafc857a5 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B lam K mem b9bbafc857a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L981-L998
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L981-L998

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_lamK_mem_b9bbafc857a5 : lamK ∈ Kset 1 (0 : Fin 3) (1 / 8) ∧ IsRatVec lamK := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«lamK_mem» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_lamK_mem_b9bbafc857a5
