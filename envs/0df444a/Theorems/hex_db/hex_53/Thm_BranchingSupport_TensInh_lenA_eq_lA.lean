-- Prove2me | Theorems.hex_db.hex_53.Thm_BranchingSupport_TensInh_lenA_eq_lA
-- name    : BranchingSupport.TensInh.lenA_eq_lA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:12:17.031205+00:00
-- url     : https://prove2.me/theorems/db533328-b796-54af-8c3b-186eaecd1d55
-- title:
--   Tens Inh: len A eq l A
-- statement:
--   The Tens Inh construction uses the len A eq l A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepOnePlusDet.lean#L28-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepOnePlusDet.lean#L28-L72

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepOnePlusDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open BranchingSupport BranchingSupport.TensInh
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem BranchingSupport.TensInh.lenA_eq_lA (z : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) (a : Fin (r + 1)) :
    lenA k r z g a = Formalism.MainNotions.S.lA k r z g a := by sorry
