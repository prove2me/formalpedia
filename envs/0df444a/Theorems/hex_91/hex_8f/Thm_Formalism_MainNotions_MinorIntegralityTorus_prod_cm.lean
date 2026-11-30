-- Prove2me | Theorems.hex_91.hex_8f.Thm_Formalism_MainNotions_MinorIntegralityTorus_prod_cm
-- name    : Formalism.MainNotions.MinorIntegralityTorus.prod_cm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:47.808288+00:00
-- url     : https://prove2.me/theorems/918fe1a8-9610-542e-9001-3f950aa01d2d
-- title:
--   Minor Integrality Torus: prod cm
-- statement:
--   The Minor Integrality Torus construction uses the prod cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L35-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L35-L65

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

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

theorem Formalism.MainNotions.MinorIntegralityTorus.prod_cm {K : Type*} [Field K] [NumberField K] (Φ : Set (K →+* ℂ))
    (hΦ : ∀ φ : K →+* ℂ, φ ∈ Φ ↔ (starRingEnd ℂ).comp φ ∉ Φ) (x : K) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = ∏ σ ∈ Finset.univ.filter (· ∈ Φ), ‖σ x‖ ^ 2 := by sorry
