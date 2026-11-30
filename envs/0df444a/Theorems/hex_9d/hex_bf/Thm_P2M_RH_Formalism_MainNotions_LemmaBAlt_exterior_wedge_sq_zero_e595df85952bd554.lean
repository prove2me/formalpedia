-- Prove2me | Theorems.hex_9d.hex_bf.Thm_P2M_RH_Formalism_MainNotions_LemmaBAlt_exterior_wedge_sq_zero_e595df85952bd554
-- name    : P2M_RH_Formalism_MainNotions_LemmaBAlt_exterior_wedge_sq_zero_e595df85952bd554
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:05.579974+00:00
-- url     : https://prove2.me/theorems/9dbf3237-3668-5077-a0f3-ffb0d2bb33ec
-- title:
--   P2 M RH Formalism Main Notions Lemma BAlt exterior wedge sq zero e595df85952bd554: P2 M RH Formalism Main Notions Lemma BAlt exterior wedge sq zero e595df85952bd554
-- statement:
--   The P2 M RH Formalism Main Notions Lemma BAlt exterior wedge sq zero e595df85952bd554 construction uses the P2 M RH Formalism Main Notions Lemma BAlt exterior wedge sq zero e595df85952bd554 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L26-L28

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

theorem P2M_RH_Formalism_MainNotions_LemmaBAlt_exterior_wedge_sq_zero_e595df85952bd554 (a : Fin k) : exteriorWedge A a * exteriorWedge A a = 0 := by sorry

alias «Formalism».«MainNotions».«LemmaBAlt».«exterior_wedge_sq_zero» := P2M_RH_Formalism_MainNotions_LemmaBAlt_exterior_wedge_sq_zero_e595df85952bd554
