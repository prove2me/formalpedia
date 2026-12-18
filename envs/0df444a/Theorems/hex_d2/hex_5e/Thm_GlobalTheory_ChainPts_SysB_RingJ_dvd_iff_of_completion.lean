-- Prove2me | Theorems.hex_d2.hex_5e.Thm_GlobalTheory_ChainPts_SysB_RingJ_dvd_iff_of_completion
-- name    : GlobalTheory.ChainPts.SysB.RingJ.dvd_iff_of_completion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:57:01.845316+00:00
-- url     : https://prove2.me/theorems/d25ea4d9-a68a-54e1-875c-0783f406d782
-- title:
--   Ring J: dvd iff of completion
-- statement:
--   The Ring J construction uses the dvd iff of completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdIffOfCompletion.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdIffOfCompletion.lean#L16-L26

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdIffOfCompletion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingJ
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain GlobalTheory.Sandwich

theorem GlobalTheory.ChainPts.SysB.RingJ.dvd_iff_of_completion {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {q : A}
    (ec : AdicCompletion (Ideal.span {q}) A ≃+* R) (he : ∀ a, ec (algebraMap A _ a) = algebraMap A R a) {a : A}
    (ha : a ∣ q) (x : A) : algebraMap A R a ∣ algebraMap A R x ↔ a ∣ x := by sorry
