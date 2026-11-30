-- Prove2me | Theorems.hex_d1.hex_97.Thm_Formalism_MainNotions_MinorIntegralityTorus_one_mem_zpow
-- name    : Formalism.MainNotions.MinorIntegralityTorus.one_mem_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:47.707697+00:00
-- url     : https://prove2.me/theorems/d197b844-cb50-5c87-a11e-3ff2a674d06f
-- title:
--   Minor Integrality Torus: one mem zpow
-- statement:
--   The Minor Integrality Torus construction uses the one mem zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L90-L102

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt

theorem Formalism.MainNotions.MinorIntegralityTorus.one_mem_zpow {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (I : Ideal R) (hI : I ≠ ⊥) (n : ℕ) :
    (1 : K) ∈ ((I : FractionalIdeal (nonZeroDivisors R) K) ^ (-(n : ℤ))) := by sorry
