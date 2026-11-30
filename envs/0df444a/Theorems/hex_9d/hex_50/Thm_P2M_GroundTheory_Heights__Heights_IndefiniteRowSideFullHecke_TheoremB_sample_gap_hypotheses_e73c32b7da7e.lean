-- Prove2me | Theorems.hex_9d.hex_50.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_gap_hypotheses_e73c32b7da7e
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_gap_hypotheses_e73c32b7da7e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:30.92414+00:00
-- url     : https://prove2.me/theorems/9d501ce1-97ce-51c5-be3d-72d537731b89
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample gap hypotheses e73c32b7da7e: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample gap
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample gap hypotheses e73c32b7da7e construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample gap hypotheses e73c32b7da7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1012-L1023
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1012-L1023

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_gap_hypotheses_e73c32b7da7e (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    let V := sampleSystem a ha₀ ha₁
    (0 : ℝ) < 1 / 8 ∧ lamK ∈ Kset 1 (0 : Fin 3) (1 / 8) ∧ (10 : ℝ) ≤ ((1000 : ℕ) : ℝ) ∧
      2 + 8 * (Fintype.card (Fin 3) : ℝ) / (1 / 8) ≤ ((1000 : ℕ) : ℝ) ∧
      2 * tauB (Fin 3) 1000 + V.C7 * sB (Fin 3) 1000 ≤ 1 / 2 ∧ V.C7 * tauB (Fin 3) 1000 ≤ 1 ∧
      V.C7 * sB (Fin 3) 1000 ≤ 1 / 8 / 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«sample_gap_hypotheses» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_gap_hypotheses_e73c32b7da7e
