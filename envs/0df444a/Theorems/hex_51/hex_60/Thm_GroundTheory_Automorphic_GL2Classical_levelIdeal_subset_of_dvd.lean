-- Prove2me | Theorems.hex_51.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_levelIdeal_subset_of_dvd
-- name    : GroundTheory.Automorphic.GL2Classical.levelIdeal_subset_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:40.998369+00:00
-- url     : https://prove2.me/theorems/51607af9-00d6-51be-9f08-c5668b10c038
-- title:
--   GL2 Classical: level Ideal subset of dvd
-- statement:
--   The GL2 Classical construction uses the level Ideal subset of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeCosets.lean#L45-L49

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

theorem GroundTheory.Automorphic.GL2Classical.levelIdeal_subset_of_dvd {p N : ℕ} (h : p ∣ N) {x : 𝔸f} (hx : x ∈ levelIdeal N) :
    x ∈ levelIdeal p := by sorry
