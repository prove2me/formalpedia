-- Prove2me | Theorems.hex_8b.hex_e1.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_eventually_finEmb
-- name    : GroundTheory.Automorphic.GL2Classical.IsWeightLevel.eventually_finEmb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:19.434135+00:00
-- url     : https://prove2.me/theorems/8be1f480-2b66-5f92-9ddf-4ce456b4bfa2
-- title:
--   Is Weight Level: eventually fin Emb
-- statement:
--   The Is Weight Level construction uses the eventually fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L56-L59

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.IsWeightLevel.eventually_finEmb {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    (g : AdelicGL ℚ 2) : ∀ᶠ y in 𝓝 (1 : FiniteAdelicGL ℚ 2), φ (g * finEmb ℚ 2 y) = φ g := by sorry
