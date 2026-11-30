-- Prove2me | Theorems.hex_a0.hex_19.Thm_GroundTheory_Automorphic_GL2Classical_isBoundedAtImInfty_slash_toReal_of_modularForm
-- name    : GroundTheory.Automorphic.GL2Classical.isBoundedAtImInfty_slash_toReal_of_modularForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:24.38551+00:00
-- url     : https://prove2.me/theorems/a019c4cc-ef81-51ff-a552-c78739ca01d7
-- title:
--   GL2 Classical: is Bounded At Im Infty slash to Real of modular Form
-- statement:
--   The GL2 Classical construction uses the is Bounded At Im Infty slash to Real of modular Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L23-L30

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

theorem GroundTheory.Automorphic.GL2Classical.isBoundedAtImInfty_slash_toReal_of_modularForm (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (δ : GL (Fin 2) ℚ) : IsBoundedAtImInfty ((f : ℍ → ℂ) ∣[k] toReal δ) := by sorry
