-- Prove2me | Theorems.hex_58.hex_e9.Thm_UpperTheory_V_AlgebraTools_finite_hom_of_topFG
-- name    : UpperTheory.V.AlgebraTools.finite_hom_of_topFG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:56.386135+00:00
-- url     : https://prove2.me/theorems/58e919ef-7cb5-416c-bebb-c0dd10e051d5
-- title:
--   Algebra Tools: finite hom of top FG
-- statement:
--   The Algebra Tools construction uses the finite hom of top FG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FiniteHomOfTopFG.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FiniteHomOfTopFG.lean#L95-L103

import Mathlib
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_14.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_FiniteHomOfTopFG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.finite_hom_of_topFG :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], TopFG G →
      (∀ (Z : Type) [Group Z] [Finite Z], {f : G →* Z | IsOpen (f.ker : Set G)}.Finite) ∧
      (∀ (M : Type) [AddCommGroup M] [Finite M] [DistribMulAction G M], (∀ m : M, IsLocallyConstant fun g : G => g • m) →
        {c : G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + g • c h}.Finite) ∧
      (∀ n : ℕ, n ≠ 0 → {H : Subgroup G | IsOpen (H : Set G) ∧ H.index = n}.Finite) := by sorry
