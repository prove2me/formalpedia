-- Prove2me | Theorems.hex_cd.hex_11.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_degrees_72960832195c
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_degrees_72960832195c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:46.067876+00:00
-- url     : https://prove2.me/theorems/cd111410-bb2d-4412-893e-479b39db017e
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample degrees 72960832195c: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample degrees 72
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample degrees 72960832195c construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample degrees 72960832195c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1078-L1081
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1078-L1081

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_degrees_72960832195c : (Finsupp.single ((0 : Fin 3), (0 : Fin 2)) 4).degree = antisymDegree (Fin 3) 2 + 1 ∧
    (X ((0 : Fin 3), (0 : Fin 2)) ^ 3 : MvPolynomial (Fin 3 × Fin 2) ℝ).IsHomogeneous (antisymDegree (Fin 3) 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«sample_degrees» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_degrees_72960832195c
