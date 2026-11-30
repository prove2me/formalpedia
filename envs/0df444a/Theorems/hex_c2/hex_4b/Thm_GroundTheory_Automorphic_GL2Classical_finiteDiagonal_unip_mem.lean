-- Prove2me | Theorems.hex_c2.hex_4b.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_unip_mem
-- name    : GroundTheory.Automorphic.GL2Classical.finiteDiagonal_unip_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:55.845366+00:00
-- url     : https://prove2.me/theorems/c24b9687-44b8-5675-b413-bfc205a2da22
-- title:
--   GL2 Classical: finite Diagonal unip mem
-- statement:
--   The GL2 Classical construction uses the finite Diagonal unip mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L196-L203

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

theorem GroundTheory.Automorphic.GL2Classical.finiteDiagonal_unip_mem (j : ℤ) :
    finiteDiagonal ℚ 2 (upperHecke 1 j) ∈ Gamma0Level N := by sorry
