-- Prove2me | Theorems.hex_be.hex_be.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_mem_Gamma0Level_of_int
-- name    : GroundTheory.Automorphic.GL2Classical.finiteDiagonal_mem_Gamma0Level_of_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:36.893116+00:00
-- url     : https://prove2.me/theorems/bebe65a1-cf3e-53bc-bab2-93fdd358e52c
-- title:
--   GL2 Classical: finite Diagonal mem Gamma0 Level of int
-- statement:
--   The GL2 Classical construction uses the finite Diagonal mem Gamma0 Level of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L94-L105

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.finiteDiagonal_mem_Gamma0Level_of_int {γ : GL (Fin 2) ℚ} (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : ∀ i j, (A i j : ℚ) = γ i j) (hB : ∀ i j, (B i j : ℚ) = (γ⁻¹ : GL (Fin 2) ℚ) i j)
    (hN : (N : ℤ) ∣ A 1 0) : finiteDiagonal ℚ 2 γ ∈ Gamma0Level N := by sorry
