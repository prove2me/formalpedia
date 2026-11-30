-- Prove2me | Theorems.hex_c4.hex_09.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_map
-- name    : Formalism.MainNotions.LemmaBAlt.ZZ_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:54.748363+00:00
-- url     : https://prove2.me/theorems/c4098ec5-f2bb-5ec2-b36b-e7d0163d61db
-- title:
--   Lemma BAlt: ZZ map
-- statement:
--   The Lemma BAlt construction uses the ZZ map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L186-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L186-L199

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
variable {R R' : Type*} [CommRing R] [CommRing R'] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.ZZ_map (φ : R →+* R') (p : ℕ) (x : Fin N → Fin k → R) (pos : Fin N → ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (hj : j ≤ N) :
    ∀ (s : ℤ) (J : Finset (Fin k)), φ (ZZ p x pos mu c j s J) = ZZ p (fun i b => φ (x i b)) pos mu c j s J := by sorry
