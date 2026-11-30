-- Prove2me | Theorems.hex_ca.hex_cb.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_mem
-- name    : Formalism.MainNotions.LemmaBAlt.ZZ_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:42.818419+00:00
-- url     : https://prove2.me/theorems/cacbf431-1e24-5b90-9467-20ad66fc2cf9
-- title:
--   Lemma BAlt: ZZ mem
-- statement:
--   The Lemma BAlt construction uses the ZZ mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L93-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L93-L107

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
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
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.ZZ_mem (Sg : Subalgebra A R) (p : ℕ) (x : Fin N → Fin k → R) (pos : Fin N → ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (hx : ∀ i b, x i b ∈ Sg) (j : ℕ) (hj : j ≤ N) :
    ∀ (s : ℤ) (J : Finset (Fin k)), ZZ p x pos mu c j s J ∈ Sg := by sorry
