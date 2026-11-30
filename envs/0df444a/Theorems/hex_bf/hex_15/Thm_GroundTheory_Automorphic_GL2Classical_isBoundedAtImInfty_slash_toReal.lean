-- Prove2me | Theorems.hex_bf.hex_15.Thm_GroundTheory_Automorphic_GL2Classical_isBoundedAtImInfty_slash_toReal
-- name    : GroundTheory.Automorphic.GL2Classical.isBoundedAtImInfty_slash_toReal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:50.438792+00:00
-- url     : https://prove2.me/theorems/bf155927-9a8a-5fb7-a795-0d2e895a0507
-- title:
--   GL2 Classical: is Bounded At Im Infty slash to Real
-- statement:
--   The GL2 Classical construction uses the is Bounded At Im Infty slash to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L156-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L156-L163

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.isBoundedAtImInfty_slash_toReal (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (δ : GL (Fin 2) ℚ) : IsBoundedAtImInfty ((f : ℍ → ℂ) ∣[k] toReal δ) := by sorry
