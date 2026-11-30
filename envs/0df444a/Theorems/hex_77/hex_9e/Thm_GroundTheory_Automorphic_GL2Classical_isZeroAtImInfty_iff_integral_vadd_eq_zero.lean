-- Prove2me | Theorems.hex_77.hex_9e.Thm_GroundTheory_Automorphic_GL2Classical_isZeroAtImInfty_iff_integral_vadd_eq_zero
-- name    : GroundTheory.Automorphic.GL2Classical.isZeroAtImInfty_iff_integral_vadd_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:42:50.637426+00:00
-- url     : https://prove2.me/theorems/779e73ee-ae91-5a5c-9230-c9841c8c2212
-- title:
--   GL2 Classical: is Zero At Im Infty iff integral vadd eq zero
-- statement:
--   The GL2 Classical construction uses the is Zero At Im Infty iff integral vadd eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L81-L85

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

theorem GroundTheory.Automorphic.GL2Classical.isZeroAtImInfty_iff_integral_vadd_eq_zero {F : ℍ → ℂ} {M : ℝ} (hM : 0 < M)
    (hper : ∀ z : ℍ, F (M +ᵥ z) = F z) (hhol : MDiff F) (hbdd : IsBoundedAtImInfty F) :
    IsZeroAtImInfty F ↔ ∀ z : ℍ, ∫ t in (0 : ℝ)..M, F (t +ᵥ z) = 0 := by sorry
