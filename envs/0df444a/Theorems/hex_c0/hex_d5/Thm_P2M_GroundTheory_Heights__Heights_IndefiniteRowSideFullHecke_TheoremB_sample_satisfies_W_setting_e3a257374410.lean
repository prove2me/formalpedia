-- Prove2me | Theorems.hex_c0.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_satisfies_W_setting_e3a257374410
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_satisfies_W_setting_e3a257374410
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:41.655445+00:00
-- url     : https://prove2.me/theorems/c0d590f3-3efe-5600-a145-d6a533be4242
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample satisfies W setting e3a257374410: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sampl
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample satisfies W setting e3a257374410 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample satisfies W setting e3a257374410 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1005-L1010
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1005-L1010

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_satisfies_W_setting_e3a257374410 (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (sampleSystem a ha₀ ha₁).TheoremWSetting (1 / 8) 0 lamK 1000 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«sample_satisfies_W_setting» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_satisfies_W_setting_e3a257374410
