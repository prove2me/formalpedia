-- Prove2me | Theorems.hex_a3.hex_ac.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_nums
-- name    : Formalism.MainNotions.GlobalTheoryTheory.Alc.nums
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:43:34.02927+00:00
-- url     : https://prove2.me/theorems/a3acd0eb-307a-59c4-a6b3-251a2be47a90
-- title:
--   Alc: nums
-- statement:
--   The Alc construction uses the nums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlcoveOf.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlcoveOf.lean#L28-L63

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Alc
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.Alc.nums {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (u : D.what₂.Word) (hN : J.NumsL D L Cn cL) :
    24 * L.sc.x ≤ L.sc.b' ∧ L.sc.b' ≤ L.sc.b ∧ (D.R.N D.R.m : ℝ) ≤ L.sc.b' ∧ 2 * L.Sc ≤ L.sc.b' ∧ 2 * L.etaSz ≤ L.sc.b' ∧
      1 ≤ L.Sc ∧ 32 * Cn ≤ L.sc.b' := by sorry
