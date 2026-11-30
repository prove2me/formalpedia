-- Prove2me | Theorems.hex_bd.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_chartDens_annulus_nonneg_a83bd110f1f5
-- name    : P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_chartDens_annulus_nonneg_a83bd110f1f5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:14.257573+00:00
-- url     : https://prove2.me/theorems/bdbfe797-741e-55c1-8c6c-2b639aaea3a4
-- title:
--   P2 M Ground Theory Heights  Heights Lelong Number Monotone chart Dens annulus nonneg a83bd110f1f5: P2 M Ground Theory Heights  Heights Lelong Number Monotone chart Dens annulus nonneg a83bd110f1f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Lelong Number Monotone chart Dens annulus nonneg a83bd110f1f5 construction uses the P2 M Ground Theory Heights  Heights Lelong Number Monotone chart Dens annulus nonneg a83bd110f1f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarLelongMono.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarLelongMono.lean#L26-L37

import Mathlib
import Definitions.hex_b8.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarLelongAnnulus
import Definitions.hex_41.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLogDensNonneg
import Definitions.hex_19.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarLelongMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.LelongNumberMonotone
variable {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (d + 1)) (Fin n) ℂ}

theorem P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_chartDens_annulus_nonneg_a83bd110f1f5 (x : Fin n → ℂ) {r s : ℝ} (hr : 0 < r) (y : Fin (d + 1) → ℂ) :
    0 ≤ chartDens J A ((euclBall x s \ euclBall x r).indicator fun _ => 1) (fun _ => logDistSq x) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LelongNumberMonotone».«chartDens_annulus_nonneg» := P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_chartDens_annulus_nonneg_a83bd110f1f5
