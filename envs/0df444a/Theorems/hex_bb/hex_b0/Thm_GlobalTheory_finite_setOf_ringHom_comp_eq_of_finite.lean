-- Prove2me | Theorems.hex_bb.hex_b0.Thm_GlobalTheory_finite_setOf_ringHom_comp_eq_of_finite
-- name    : GlobalTheory.finite_setOf_ringHom_comp_eq_of_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:37:56.206935+00:00
-- url     : https://prove2.me/theorems/bbb04ba7-039c-52eb-96e1-f7b31b8eee24
-- title:
--   Global Theory: finite set Of ring Hom comp eq of finite
-- statement:
--   The Global Theory construction uses the finite set Of ring Hom comp eq of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSetOfRingHomCompEqOfFinite.lean#L8-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSetOfRingHomCompEqOfFinite.lean#L8-L41

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_dd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetOfRingHomCompEqOfFinite
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.finite_setOf_ringHom_comp_eq_of_finite : ∀ (A Ω K : Type) [CommRing A] [CommRing Ω] [Field K]
    (φ : A →+* Ω) (ρ : A →+* K), φ.Finite → Set.Finite {τ : Ω →+* K | τ.comp φ = ρ} := by sorry
