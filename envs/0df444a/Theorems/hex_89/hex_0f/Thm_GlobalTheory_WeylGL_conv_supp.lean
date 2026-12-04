-- Prove2me | Theorems.hex_89.hex_0f.Thm_GlobalTheory_WeylGL_conv_supp
-- name    : GlobalTheory.WeylGL.conv_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:59:07.713742+00:00
-- url     : https://prove2.me/theorems/890fcf9c-af5c-55ab-a9f3-8a01d0e7f9a1
-- title:
--   Weyl GL: conv supp
-- statement:
--   The Weyl GL construction uses the conv supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L103-L107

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

theorem GlobalTheory.WeylGL.conv_supp (hK : IsCommensurated K) {a b g : G} (h : conv K (dosetInd ℂ K a) (dosetInd ℂ K b) g ≠ 0) :
    ∃ x y, (∃ c ∈ K, ∃ d ∈ K, x = c * a * d) ∧ (∃ c ∈ K, ∃ d ∈ K, y = c * b * d) ∧ g = x * y := by sorry
