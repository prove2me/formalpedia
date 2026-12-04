-- Prove2me | Theorems.hex_c3.hex_5c.Thm_P2M_Formalism_MainNotions_Inhab_norm_form__17a2bd752311
-- name    : P2M_Formalism_MainNotions_Inhab_norm_form__17a2bd752311
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:03.164096+00:00
-- url     : https://prove2.me/theorems/c35cc88f-6155-5c80-906f-aa540ac0e39d
-- title:
--   P2 M Formalism Main Notions Inhab norm form  17a2bd752311: P2 M Formalism Main Notions Inhab norm form  17a2bd752311
-- statement:
--   The P2 M Formalism Main Notions Inhab norm form  17a2bd752311 construction uses the P2 M Formalism Main Notions Inhab norm form  17a2bd752311 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L35-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L35-L54

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_MainNotions_Inhab_norm_form__17a2bd752311 (u v : ℤ) (T M : ℕ) (hT : (T : ℤ) = (1 + M * u) ^ 2 + H.d * (M * v) ^ 2) :
    ∃ π ρ : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (ρ : H.E) ∈ H.K ∧ (π : H.E) - 1 = (M : H.E) * ρ ∧
      (π : H.E) * H.conj (π : H.E) = (T : H.E) := by sorry

alias «Formalism».«MainNotions».«Inhab».«norm_form'» := P2M_Formalism_MainNotions_Inhab_norm_form__17a2bd752311
