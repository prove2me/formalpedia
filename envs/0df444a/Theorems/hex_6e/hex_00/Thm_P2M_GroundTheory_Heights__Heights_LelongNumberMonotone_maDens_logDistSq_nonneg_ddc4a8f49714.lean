-- Prove2me | Theorems.hex_6e.hex_00.Thm_P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_maDens_logDistSq_nonneg_ddc4a8f49714
-- name    : P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_maDens_logDistSq_nonneg_ddc4a8f49714
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:18.648135+00:00
-- url     : https://prove2.me/theorems/6e009bdd-56b2-445e-b316-deb465a2ff5d
-- title:
--   P2 M Ground Theory Heights  Heights Lelong Number Monotone ma Dens log Dist Sq nonneg ddc4a8f49714: P2 M Ground Theory Heights  Heights Lelong Number Monotone ma Dens log Dist Sq nonneg ddc4a8f49714
-- statement:
--   The P2 M Ground Theory Heights  Heights Lelong Number Monotone ma Dens log Dist Sq nonneg ddc4a8f49714 construction uses the P2 M Ground Theory Heights  Heights Lelong Number Monotone ma Dens log Dist Sq nonneg ddc4a8f49714 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarLelongMono.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarLelongMono.lean#L16-L24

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

theorem P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_maDens_logDistSq_nonneg_ddc4a8f49714 (x z : Fin n → ℂ) (s : (Fin (d + 1) → ℂ) → Fin n → ℂ) (hzx : z ≠ x)
    (hs : IsSheetAt J A z s) :
    0 ≤ ReciprocityTheory.AnForm.maDens (fun _ : Fin (d + 1) => logDistSq x ∘ s) (A *ᵥ z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LelongNumberMonotone».«maDens_logDistSq_nonneg» := P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_maDens_logDistSq_nonneg_ddc4a8f49714
