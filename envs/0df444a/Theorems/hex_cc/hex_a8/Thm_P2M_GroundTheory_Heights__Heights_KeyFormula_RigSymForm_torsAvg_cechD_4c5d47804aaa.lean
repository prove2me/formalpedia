-- Prove2me | Theorems.hex_cc.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_cechD_4c5d47804aaa
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_cechD_4c5d47804aaa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:59:03.37253+00:00
-- url     : https://prove2.me/theorems/cca87a5f-37cb-518d-b131-f0c831689489
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg cech D 4c5d47804aaa: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg cech D 4c5d47804aaa
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg cech D 4c5d47804aaa construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg cech D 4c5d47804aaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L42-L49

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_cechD_4c5d47804aaa {N m r : ℕ} (ψ : Finset (Fin (r + 1)) → P.Fn) (J : Finset (Fin (r + 1)))
    (z : Fin P.g → ℂ) :
    cechD (fun I => P.torsAvg N m (ψ I)) J z = P.torsAvg N m (cechD ψ J) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«torsAvg_cechD» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_cechD_4c5d47804aaa
