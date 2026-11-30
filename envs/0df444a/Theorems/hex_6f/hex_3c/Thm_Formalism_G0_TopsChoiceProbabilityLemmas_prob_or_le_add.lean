-- Prove2me | Theorems.hex_6f.hex_3c.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_prob_or_le_add
-- name    : Formalism.G0.TopsChoiceProbabilityLemmas.prob_or_le_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:25:38.79935+00:00
-- url     : https://prove2.me/theorems/6f3c0d36-35ec-487b-b489-78856034ed20
-- title:
--   Tops Choice Probability Lemmas: prob or le add
-- statement:
--   The Tops Choice Probability Lemmas construction uses the prob or le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L152-L160

import Definitions.hex_a3.hex_53.Def_Formalism_SubspaceCounting_GoodOrbitIntervalTileCondition
import Definitions.hex_cb.hex_f5.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartA
import Definitions.hex_83.hex_8f.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_ChoiceOfTopsRefined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.G0
open Formalism.G0.TopsChoiceProbabilityLemmas
open TopsConditionalProbabilityWindows

theorem Formalism.G0.TopsChoiceProbabilityLemmas.prob_or_le_add {U : Finset ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (A B : Finset ℕ → Prop) :
    P U δ (fun t => A t ∨ B t) ≤ P U δ A + P U δ B := by sorry
