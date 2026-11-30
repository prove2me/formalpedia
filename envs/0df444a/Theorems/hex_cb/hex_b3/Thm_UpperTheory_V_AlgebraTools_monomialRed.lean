-- Prove2me | Theorems.hex_cb.hex_b3.Thm_UpperTheory_V_AlgebraTools_monomialRed
-- name    : UpperTheory.V.AlgebraTools.monomialRed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:52.643776+00:00
-- url     : https://prove2.me/theorems/cbb3b75b-4293-5aa2-809c-56d1e9021af3
-- title:
--   Algebra Tools: monomial Red
-- statement:
--   The Algebra Tools construction uses the monomial Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/MonomialRed.lean#L92-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/MonomialRed.lean#L92-L203

import Mathlib
import Definitions.hex_27.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CharPerm
import Definitions.hex_cc.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_MonomialRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
set_option maxHeartbeats 800000

theorem UpperTheory.V.AlgebraTools.monomialRed :
    ∀ (K k B G : Type) [Field K] [IsAlgClosed K] [Field k] [CommRing B] [Group G] (n : ℕ) (r : G →* Matrix (Fin n) (Fin n) K)
      (j : B →+* K) (φ : B →+* k) (χ : Fin n → G →* kˣ), Function.Injective j →
      (∀ g, ∃ p : B[X], p.map j = (r g).charpoly ∧ p.map φ = ∏ i, (X - C (χ i g : k))) →
      ∀ (b : Module.Basis (Fin n) K (Fin n → K)) (π : G →* Equiv.Perm (Fin n)),
      (∀ g i, ∃ a : K, r g *ᵥ b i = a • b (π g i)) → (∀ i j, ∃ g, π g i = j) → ∀ g ∈ π.ker, ∀ s t, χ s g = χ t g := by sorry
