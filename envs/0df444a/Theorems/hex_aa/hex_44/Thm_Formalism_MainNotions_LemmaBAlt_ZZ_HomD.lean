-- Prove2me | Theorems.hex_aa.hex_44.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_HomD
-- name    : Formalism.MainNotions.LemmaBAlt.ZZ_HomD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:58.124714+00:00
-- url     : https://prove2.me/theorems/aa448aac-4a3a-5c72-bbc2-c289d27d9ff9
-- title:
--   Lemma BAlt: ZZ Hom D
-- statement:
--   The Lemma BAlt construction uses the ZZ Hom D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L237-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L237-L256

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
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
variable {R : Type*} [CommRing R] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.ZZ_HomD (p : ℕ) (x : Fin N → Fin k → MvPolynomial (Fin N × Fin k) R) (pos : Fin N → ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (hmono : Monotone pos) (hx : ∀ i b, HomD (eI i) (x i b))
    (j : ℕ) (hj : j ≤ N) :
    ∀ s : ℤ, (∀ i : Fin N, i.val < j → IsUsed mu c i → pos i ≤ s) → ∀ J,
      HomD (dgS p pos mu c j s) (ZZ p x pos mu c j s J) := by sorry
