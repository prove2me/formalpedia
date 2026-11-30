-- Prove2me | Theorems.hex_56.hex_09.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_div_dfaaa499de40
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_div_dfaaa499de40
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:59:02.399101+00:00
-- url     : https://prove2.me/theorems/5609ab3f-2e37-433b-81b7-10e8815913b4
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg div dfaaa499de40: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg div dfaaa499de40
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg div dfaaa499de40 construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg div dfaaa499de40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L51-L64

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_div_dfaaa499de40 {n d k m : ℕ} {F G Y : P.Fn} {z : Fin P.g → ℂ}
    (hY : ∀ u v : Fin P.g → Fin m, Y (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) =
      P.autL d (torsIdx u) (torsIdx v) ((m : ℂ) • z) * Y z) (hY0 : Y z ≠ 0)
    (hG : ∀ u v : Fin P.g → Fin m, G (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) =
      F (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) /
        Y (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) ^ k) :
    P.torsAvg n m G z = P.torsAvg (n + d * k) m F z / Y z ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«torsAvg_div» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_div_dfaaa499de40
