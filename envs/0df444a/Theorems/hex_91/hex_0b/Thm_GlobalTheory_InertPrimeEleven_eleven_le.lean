-- Prove2me | Theorems.hex_91.hex_0b.Thm_GlobalTheory_InertPrimeEleven_eleven_le
-- name    : GlobalTheory.InertPrimeEleven.eleven_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:17.940966+00:00
-- url     : https://prove2.me/theorems/910b6803-46d3-5c9b-a3d3-99ba2d194fb4
-- title:
--   Inert Prime Eleven: eleven le
-- statement:
--   The Inert Prime Eleven construction uses the eleven le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElevenLeInertOddPrimeImagQuadraticLargeScale.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElevenLeInertOddPrimeImagQuadraticLargeScale.lean#L11-L26

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_8e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LtPrime
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_57.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElevenLeInertOddPrimeImagQuadraticLargeScale
import Theorems.hex_d1.hex_b2.Thm_Formalism_MainNotions_SizesAt_eleven_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.InertPrimeEleven

theorem GlobalTheory.InertPrimeEleven.eleven_le : ∀ eps : ℝ, 0 < eps → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (l : ℕ),
    L.sc.ez = eps → x0 ≤ L.sc.x → l.Prime → InertUnr D l → 11 ≤ l := by sorry
