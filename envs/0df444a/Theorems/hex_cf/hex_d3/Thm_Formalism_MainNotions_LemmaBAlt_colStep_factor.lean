-- Prove2me | Theorems.hex_cf.hex_d3.Thm_Formalism_MainNotions_LemmaBAlt_colStep_factor
-- name    : Formalism.MainNotions.LemmaBAlt.colStep_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:14:56.724442+00:00
-- url     : https://prove2.me/theorems/cfd33c3a-6a9e-59f3-82b5-e1526798773e
-- title:
--   Lemma BAlt: col Step factor
-- statement:
--   The Lemma BAlt construction uses the col Step factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L118-L131

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' : Type*} [CommRing R] [CommRing R'] {k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.colStep_factor (W : R) (π : R →+* R') (c : ℤ) (hP hN : ℕ) (hne : hP ≠ hN) (y : Fin k → R)
    (V : Finset (Fin k) → R) (n' : Fin k → R') (S' : Finset (Fin k) → R')
    (H : ∀ m J, (((hP < hN ∧ 1 ≤ c) ∨ (hN < hP ∧ ¬ 1 ≤ c)) → m ∈ J →
          ∃ u, y m * V (J.erase m) = W * u ∧ π u = n' m * S' (J.erase m)) ∧
        (((hP < hN ∧ ¬ 1 ≤ c) ∨ (hN < hP ∧ 1 ≤ c)) → m ∉ J →
          ∃ u, y m * V (insert m J) = W * u ∧ π u = n' m * S' (insert m J))) (J : Finset (Fin k)) :
    ∃ Y, colStep c hP hN y V J = W * Y ∧ π Y = colStep c hP hN n' S' J := by sorry
