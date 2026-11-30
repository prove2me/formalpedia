-- Prove2me | Theorems.hex_af.hex_5d.Thm_GroundTheory_Automorphic_GL2Classical_exists_fin_add_mul_mem_levelIdeal
-- name    : GroundTheory.Automorphic.GL2Classical.exists_fin_add_mul_mem_levelIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:07.844829+00:00
-- url     : https://prove2.me/theorems/af5d5fbb-3880-42f0-be54-4b80eafbecdb
-- title:
--   GL2 Classical: exists fin add mul mem level Ideal
-- statement:
--   The GL2 Classical construction uses the exists fin add mul mem level Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L77-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L77-L103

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

theorem GroundTheory.Automorphic.GL2Classical.exists_fin_add_mul_mem_levelIdeal {p : ℕ} [hp : Fact p.Prime] {b d : 𝔸f}
    (hb : b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) (hd : d ∈ integralFiniteAdeles (𝓞 ℚ) ℚ)
    (hdp : d ∉ levelIdeal p) : ∃ j : Fin p, b + ((j : ℕ) : 𝔸f) * d ∈ levelIdeal p := by sorry
