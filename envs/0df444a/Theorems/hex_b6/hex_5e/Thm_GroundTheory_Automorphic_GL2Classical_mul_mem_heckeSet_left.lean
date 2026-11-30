-- Prove2me | Theorems.hex_b6.hex_5e.Thm_GroundTheory_Automorphic_GL2Classical_mul_mem_heckeSet_left
-- name    : GroundTheory.Automorphic.GL2Classical.mul_mem_heckeSet_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:40.226079+00:00
-- url     : https://prove2.me/theorems/b65e7c96-cb56-5bac-abd9-f659e1aa5924
-- title:
--   GL2 Classical: mul mem hecke Set left
-- statement:
--   The GL2 Classical construction uses the mul mem hecke Set left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L417-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L417-L423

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
variable (p : ℕ) [NeZero p]
variable [Fact p.Prime]
omit [Fact p.Prime]

theorem GroundTheory.Automorphic.GL2Classical.mul_mem_heckeSet_left {k g : FiniteAdelicGL ℚ 2} (hk : k ∈ Gamma0Level N) :
    k * g ∈ heckeSet N p ↔ g ∈ heckeSet N p := by sorry
