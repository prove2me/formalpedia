-- Prove2me | Theorems.hex_90.hex_1c.Thm_GlobalTheory_InertSquareNorm_isSquare_absNorm
-- name    : GlobalTheory.InertSquareNorm.isSquare_absNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:39:12.29065+00:00
-- url     : https://prove2.me/theorems/901ce18d-2453-4bcb-a4ca-12e6c1c92043
-- title:
--   Inert Square Norm: is Square abs Norm
-- statement:
--   The Inert Square Norm construction uses the is Square abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSquareCardOfInvolution.lean#L41-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSquareCardOfInvolution.lean#L41-L78

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSquareCardOfInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertSquareNorm
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical

theorem GlobalTheory.InertSquareNorm.isSquare_absNorm : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ P : HeightOneSpectrum (𝓞 E), Formalism.HermitianLatticesTheory.conjIdeal (K := E) P.asIdeal = P.asIdeal → IsSquare (Ideal.absNorm P.asIdeal) := by sorry
