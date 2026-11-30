-- Prove2me | Theorems.hex_9a.hex_a6.Thm_GlobalTheory_SnMass_RootUniq_ptEntry_inj
-- name    : GlobalTheory.SnMass.RootUniq.ptEntry_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:01:14.643788+00:00
-- url     : https://prove2.me/theorems/9aa69b1f-bfcd-507e-83b9-42bffa4fe7a4
-- title:
--   Root Uniq: pt Entry inj
-- statement:
--   The Root Uniq construction uses the pt Entry inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L58-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L58-L91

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

theorem GlobalTheory.SnMass.RootUniq.ptEntry_inj : ∀ (bs bs' : List (ℂ × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → (∀ b ∈ bs', b.1 ≠ 0 ∧ 1 ≤ b.2) →
    (bs.map Prod.snd).sum = (bs'.map Prod.snd).sum →
    (∀ i j, i < (bs.map Prod.snd).sum → j < (bs.map Prod.snd).sum → ptEntry bs i j = ptEntry bs' i j) → bs = bs'
  := by sorry
