-- Prove2me | Theorems.hex_d4.hex_58.Thm_GroundTheory_Automorphic_Anisotropic_exists_adelicNorm_le_mul_pow
-- name    : GroundTheory.Automorphic.Anisotropic.exists_adelicNorm_le_mul_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:52.67926+00:00
-- url     : https://prove2.me/theorems/d45866f6-a942-531a-bfd7-b6e55cfe7b31
-- title:
--   Anisotropic: exists adelic Norm le mul pow
-- statement:
--   The Anisotropic construction uses the exists adelic Norm le mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L72-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L72-L164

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

theorem GroundTheory.Automorphic.Anisotropic.exists_adelicNorm_le_mul_pow (hd : 0 < d) (Φ : (Fin N → 𝔸[K]) → Fin m → 𝔸[K])
    (Φv : ∀ v : HeightOneSpectrum (𝓞 K), (Fin N → v.adicCompletion K) → Fin m → v.adicCompletion K)
    (Φw : ∀ w : InfinitePlace K, (Fin N → w.Completion) → Fin m → w.Completion)
    (hv : ∀ v y, Reduction.finComp v (Φ y) = Φv v (Reduction.finComp v y))
    (hw : ∀ w y, Reduction.infComp w (Φ y) = Φw w (Reduction.infComp w y))
    (hvh : ∀ v (t : v.adicCompletion K) y, Φv v (t • y) = t ^ d • Φv v y)
    (hwh : ∀ w (t : w.Completion) y, Φw w (t • y) = t ^ d • Φw w y)
    (hvB : ∀ v, ∃ B : ℝ, ∀ y, ‖y‖ ≤ 1 → ‖Φv v y‖ ≤ B)
    (hv1 : ∀ᶠ v in cofinite, ∀ y, ‖y‖ ≤ 1 → ‖Φv v y‖ ≤ 1)
    (hwB : ∀ w, ∃ B : ℝ, ∀ y, ‖y‖ ≤ 1 → ‖Φw w y‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, Reduction.HasFiniteContent y → Reduction.HasFiniteContent (Φ y) →
      Reduction.adelicNorm (Φ y) ≤ C * Reduction.adelicNorm y ^ d := by sorry
