-- Prove2me | Theorems.hex_cb.hex_81.Thm_P2M_Formalism_MainNotions_LemmaBAlt_single_vecMul__e5589fe5832c
-- name    : P2M_Formalism_MainNotions_LemmaBAlt_single_vecMul__e5589fe5832c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:58.834523+00:00
-- url     : https://prove2.me/theorems/cb8168e7-950c-5ec8-a6f5-306d96d53c82
-- title:
--   P2 M Formalism Main Notions Lemma BAlt single vec Mul  e5589fe5832c: P2 M Formalism Main Notions Lemma BAlt single vec Mul  e5589fe5832c
-- statement:
--   The P2 M Formalism Main Notions Lemma BAlt single vec Mul  e5589fe5832c construction uses the P2 M Formalism Main Notions Lemma BAlt single vec Mul  e5589fe5832c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L86-L88

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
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
variable {k : ℕ} {A : Type*} [CommRing A]

theorem P2M_Formalism_MainNotions_LemmaBAlt_single_vecMul__e5589fe5832c (b : Fin k) (m : Matrix (Fin k) (Fin k) A) : Matrix.vecMul (Pi.single b 1) m = m b := by sorry

alias «Formalism».«MainNotions».«LemmaBAlt».«single_vecMul'» := P2M_Formalism_MainNotions_LemmaBAlt_single_vecMul__e5589fe5832c
