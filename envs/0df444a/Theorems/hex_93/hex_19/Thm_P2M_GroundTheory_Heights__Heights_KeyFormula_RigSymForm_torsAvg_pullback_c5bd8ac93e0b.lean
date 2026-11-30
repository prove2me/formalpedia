-- Prove2me | Theorems.hex_93.hex_19.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_pullback_c5bd8ac93e0b
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_pullback_c5bd8ac93e0b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:57.888675+00:00
-- url     : https://prove2.me/theorems/93195026-0169-5401-80ef-04b5eff1968d
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg pullback c5bd8ac93e0b: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg pullback c5bd8ac93e0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg pullback c5bd8ac93e0b construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg pullback c5bd8ac93e0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L66-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L66-L83

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_pullback_c5bd8ac93e0b {n m : ℕ} (hm : 1 ≤ m) {G : P.Fn} {w : Fin P.g → ℂ}
    (hG : ∀ u v : Fin P.g → Fin m, G (w + P.latVec (torsIdx u) (torsIdx v)) =
      P.autL n (torsIdx u) (torsIdx v) w * G w) :
    P.torsAvg n m (fun z => G ((m : ℂ) • z)) ((m : ℂ)⁻¹ • w) = G w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«torsAvg_pullback» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_pullback_c5bd8ac93e0b
