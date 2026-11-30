-- Prove2me | Theorems.hex_cb.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_thmBError_fd2089deb5ab
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_thmBError_fd2089deb5ab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:52.139317+00:00
-- url     : https://prove2.me/theorems/cb8edac8-bcaa-543c-9271-603c3d7177c5
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample thm BError fd2089deb5ab: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample thm BEr
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample thm BError fd2089deb5ab construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample thm BError fd2089deb5ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1072-L1076
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1072-L1076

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_thmBError_fd2089deb5ab (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (B : ℕ) :
    (sampleSystem a ha₀ ha₁).IsThmBError B 0 0 (samplePoly a - a • (antisymDelta (Fin 3) 2 * ellPoly)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«sample_thmBError» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_thmBError_fd2089deb5ab
