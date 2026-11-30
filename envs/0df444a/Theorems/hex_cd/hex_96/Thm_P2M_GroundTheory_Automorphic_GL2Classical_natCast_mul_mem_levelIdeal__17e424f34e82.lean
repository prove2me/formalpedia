-- Prove2me | Theorems.hex_cd.hex_96.Thm_P2M_GroundTheory_Automorphic_GL2Classical_natCast_mul_mem_levelIdeal__17e424f34e82
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_natCast_mul_mem_levelIdeal__17e424f34e82
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:51.439022+00:00
-- url     : https://prove2.me/theorems/cd96cd1f-b187-5cdf-9995-839260843e9d
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical nat Cast mul mem level Ideal  17e424f34e82: P2 M Ground Theory Automorphic GL2 Classical nat Cast mul mem level Ideal  17e424f34e82
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical nat Cast mul mem level Ideal  17e424f34e82 construction uses the P2 M Ground Theory Automorphic GL2 Classical nat Cast mul mem level Ideal  17e424f34e82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L41-L43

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

theorem P2M_GroundTheory_Automorphic_GL2Classical_natCast_mul_mem_levelIdeal__17e424f34e82 {N m : ℕ} {x : 𝔸f} (hx : x ∈ levelIdeal N) :
    (m : 𝔸f) * x ∈ levelIdeal N := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«natCast_mul_mem_levelIdeal'» := P2M_GroundTheory_Automorphic_GL2Classical_natCast_mul_mem_levelIdeal__17e424f34e82
