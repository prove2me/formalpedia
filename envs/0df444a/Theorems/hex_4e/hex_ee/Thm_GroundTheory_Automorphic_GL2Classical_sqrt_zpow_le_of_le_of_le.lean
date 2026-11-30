-- Prove2me | Theorems.hex_4e.hex_ee.Thm_GroundTheory_Automorphic_GL2Classical_sqrt_zpow_le_of_le_of_le
-- name    : GroundTheory.Automorphic.GL2Classical.sqrt_zpow_le_of_le_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:24.373382+00:00
-- url     : https://prove2.me/theorems/4eeebc2e-8df9-52f6-9764-479fb6487374
-- title:
--   GL2 Classical: sqrt zpow le of le of le
-- statement:
--   The GL2 Classical construction uses the sqrt zpow le of le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L214-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L214-L250

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.sqrt_zpow_le_of_le_of_le {Y t₀ C H : ℝ} (ht₀ : 0 < t₀) (hY : t₀ ≤ Y) (hYC : Y ≤ C * H ^ 4)
    (hH : 1 ≤ H) (k : ℤ) :
    Real.sqrt Y ^ k ≤
      (max 1 (Real.sqrt t₀)⁻¹) ^ k.natAbs * (max 1 (Real.sqrt C)) ^ k.natAbs * H ^ (2 * k.natAbs) := by sorry
