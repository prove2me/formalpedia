-- Prove2me | Theorems.hex_62.hex_41.Thm_Formalism_MainNotions_S_Pv_LemmaJ_conj_conj_id
-- name    : Formalism.MainNotions.S.Pv.LemmaJ.conj_conj_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:47:42.248863+00:00
-- url     : https://prove2.me/theorems/624159a4-49ff-411d-afaf-95283d5254b1
-- title:
--   Lemma J: conj conj id
-- statement:
--   The Lemma J construction uses the conj conj id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpRootCut.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpRootCut.lean#L61-L69

import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem Formalism.MainNotions.S.Pv.LemmaJ.conj_conj_id {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) :
    (fun x : Mt k r => fun i j => (g⁻¹ * Matrix.of (fun i j => (g * Matrix.of x * g⁻¹) i j) * g) i j) = id := by sorry
