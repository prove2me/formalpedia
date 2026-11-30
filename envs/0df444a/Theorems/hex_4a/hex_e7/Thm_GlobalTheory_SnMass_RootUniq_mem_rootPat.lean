-- Prove2me | Theorems.hex_4a.hex_e7.Thm_GlobalTheory_SnMass_RootUniq_mem_rootPat
-- name    : GlobalTheory.SnMass.RootUniq.mem_rootPat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:30:05.328056+00:00
-- url     : https://prove2.me/theorems/4ae77818-1f59-4801-b4ed-6d6333759a4c
-- title:
--   Root Uniq: mem root Pat
-- statement:
--   The Root Uniq construction uses the mem root Pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L160-L162

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq

theorem GlobalTheory.SnMass.RootUniq.mem_rootPat {r : ℕ} (p : Point ℂ (r + 1)) (q : Fin (r + 1) × Fin (r + 1)) :
    q ∈ rootPat p ↔ q.1 < q.2 ∧ blockIdx p.1 q.1.val = blockIdx p.1 q.2.val := by sorry
