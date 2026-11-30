-- Prove2me | Theorems.hex_85.hex_a0.Thm_GroundTheory_Automorphic_GL2Classical_inv_mul_mem_Gamma0Level_of
-- name    : GroundTheory.Automorphic.GL2Classical.inv_mul_mem_Gamma0Level_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:54.142443+00:00
-- url     : https://prove2.me/theorems/85a04b1e-a2be-5b37-b6da-60e0b2ed6d23
-- title:
--   GL2 Classical: inv mul mem Gamma0 Level of
-- statement:
--   The GL2 Classical construction uses the inv mul mem Gamma0 Level of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L131-L145

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.inv_mul_mem_Gamma0Level_of (ξ g : FiniteAdelicGL ℚ 2) (M : Matrix (Fin 2) (Fin 2) 𝔸f)
    (hM : (ξ : Matrix (Fin 2) (Fin 2) 𝔸f) * M = g)
    (hent : ∀ a b, M a b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) (hc : M 1 0 ∈ levelIdeal N)
    (u : 𝔸fˣ) (hu : M.det = u) (hu' : (u⁻¹ : 𝔸fˣ).val ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    ξ⁻¹ * g ∈ Gamma0Level N := by sorry
