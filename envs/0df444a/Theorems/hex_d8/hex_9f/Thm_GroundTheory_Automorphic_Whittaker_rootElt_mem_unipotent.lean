-- Prove2me | Theorems.hex_d8.hex_9f.Thm_GroundTheory_Automorphic_Whittaker_rootElt_mem_unipotent
-- name    : GroundTheory.Automorphic.Whittaker.rootElt_mem_unipotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T14:17:28.514702+00:00
-- url     : https://prove2.me/theorems/d89f0b48-cbae-4b81-ac28-9122fedb2a07
-- title:
--   Whittaker: root Elt mem unipotent
-- statement:
--   The Whittaker construction uses the root Elt mem unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/WhittakerGroups.lean#L364-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/WhittakerGroups.lean#L364-L372

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_70.hex_4e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_NormZpow
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Matrix DoubleCoset
variable {F : Type*} [Field F] {n : ℕ}
variable (ψ₀ : AddChar F ℂ)

theorem GroundTheory.Automorphic.Whittaker.rootElt_mem_unipotent {i j : Fin n} (h : i < j) (a : F) :
    rootElt i j a ∈ Iwasawa.unipotent F n := by sorry
