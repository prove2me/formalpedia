-- Prove2me | Theorems.hex_87.hex_84.Thm_GroundTheory_Automorphic_Anisotropic_exists_pos_le_height_of_bound
-- name    : GroundTheory.Automorphic.Anisotropic.exists_pos_le_height_of_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:16.837169+00:00
-- url     : https://prove2.me/theorems/87844960-1504-5c67-bb25-791788d3b7ed
-- title:
--   Anisotropic: exists pos le height of bound
-- statement:
--   The Anisotropic construction uses the exists pos le height of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L217-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L217-L247

import Mathlib
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix Filter
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K] {N m d : ℕ}

theorem GroundTheory.Automorphic.Anisotropic.exists_pos_le_height_of_bound {n : ℕ} (G : Set (AdelicGLn.AdelicGL K n))
    (Φ : (Fin n → 𝔸[K]) → Fin m → 𝔸[K]) {C : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hΦ : ∀ y, Reduction.HasFiniteContent y → Reduction.HasFiniteContent (Φ y) →
      Reduction.adelicNorm (Φ y) ≤ C * Reduction.adelicNorm y ^ d)
    (hG : ∀ g ∈ G, ∀ x : Fin n → K, x ≠ 0 → ∃ s : GroundTheory.Global.IdeleGroup K,
      1 ≤ (GroundTheory.Global.IdeleGroup.ideleModule K s : ℝ) ∧ ∃ z : Fin m → K, z ≠ 0 ∧
        Φ (Reduction.ratVec x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])) =
          (s : 𝔸[K]) • Reduction.ratVec z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ G, ∀ x : Fin n → K, x ≠ 0 → ε ≤ Reduction.height g x := by sorry
