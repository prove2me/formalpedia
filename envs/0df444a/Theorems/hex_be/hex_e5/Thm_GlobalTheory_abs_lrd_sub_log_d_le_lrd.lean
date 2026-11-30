-- Prove2me | Theorems.hex_be.hex_e5.Thm_GlobalTheory_abs_lrd_sub_log_d_le_lrd
-- name    : GlobalTheory.abs_lrd_sub_log_d_le_lrd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:02.676317+00:00
-- url     : https://prove2.me/theorems/bee5236d-7bf7-5a00-9460-60090bc0bcf4
-- title:
--   Global Theory: abs lrd sub log d le lrd
-- statement:
--   The Global Theory construction uses the abs lrd sub log d le lrd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLogRootDiscSubLogHostPrimeLe.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLogRootDiscSubLogHostPrimeLe.lean#L47-L63

import Mathlib
import Definitions.hex_b4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticSubfieldRootDiscriminant
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_ba.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogRootDiscSubLogHostPrimeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory

theorem GlobalTheory.abs_lrd_sub_log_d_le_lrd :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
      |GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E - Real.log H.d| ≤ GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E := by sorry
