-- Prove2me | Theorems.hex_78.hex_21.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_marked_inter
-- name    : Formalism.G0.TopsChoiceProbabilityLemmas.marked_inter
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:10:56.804988+00:00
-- url     : https://prove2.me/theorems/7821511f-20f6-43e0-9493-cc827cf9980a
-- title:
--   Tops Choice Probability Lemmas: marked inter
-- statement:
--   The Tops Choice Probability Lemmas construction uses the marked inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L290-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/ChoiceOfTopsRefined.lean#L290-L299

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

theorem Formalism.G0.TopsChoiceProbabilityLemmas.marked_inter (t : Finset ℕ) (r u s : ℕ) :
    Marked t r u s ↔ Marked (t ∩ tile r u s) r u s := by sorry
