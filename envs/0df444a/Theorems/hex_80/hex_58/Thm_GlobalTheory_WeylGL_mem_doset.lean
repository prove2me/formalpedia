-- Prove2me | Theorems.hex_80.hex_58.Thm_GlobalTheory_WeylGL_mem_doset
-- name    : GlobalTheory.WeylGL.mem_doset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:45:51.346012+00:00
-- url     : https://prove2.me/theorems/805804ae-6ab1-5cb6-8d5a-b5c1d1657111
-- title:
--   Weyl GL: mem doset
-- statement:
--   The Weyl GL construction uses the mem doset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L15-L17

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.WeylGL.mem_doset {g x : G} :
    x ∈ DoubleCoset.doubleCoset g (K : Set G) K ↔ ∃ a ∈ K, ∃ b ∈ K, x = a * g * b := by sorry
