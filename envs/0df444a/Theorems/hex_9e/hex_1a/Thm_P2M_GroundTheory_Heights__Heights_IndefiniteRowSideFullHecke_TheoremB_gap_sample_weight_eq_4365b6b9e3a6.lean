-- Prove2me | Theorems.hex_9e.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_gap_sample_weight_eq_4365b6b9e3a6
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_gap_sample_weight_eq_4365b6b9e3a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:43:24.001655+00:00
-- url     : https://prove2.me/theorems/9e1a63f0-460f-4fa1-b17e-a43d4443ec5d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B gap sample weight eq 4365b6b9e3a6: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B gap sample
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B gap sample weight eq 4365b6b9e3a6 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B gap sample weight eq 4365b6b9e3a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L978-L979
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L978-L979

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_gap_sample_weight_eq_4365b6b9e3a6 (τ : Fin 3) : gap2 lamK τ = if τ = 0 then 0 else 1 / 4 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«gap_sample_weight_eq» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_gap_sample_weight_eq_4365b6b9e3a6
