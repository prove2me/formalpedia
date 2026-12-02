-- Prove2me | Theorems.hex_9d.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_card_le_of_frames
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.card_le_of_frames
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:27:42.042821+00:00
-- url     : https://prove2.me/theorems/9defeeaf-14dc-559e-8877-83617aabf12d
-- title:
--   Trace Integrality: card le of frames
-- statement:
--   The Trace Integrality construction uses the card le of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean#L36-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean#L36-L92

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.card_le_of_frames (S : HSpace E) (M n : ℕ) {ι : Type} [Fintype ι]
    (L : ι → Submodule (𝓞 E) S.V) (e : ι → Fin n → S.V)
    (he : ∀ c a, e c a ∈ dualSub S (L c))
    (hsep : ∀ c c', SameCls S M (L c) (L c') (e c) (e c') → c = c')
    (R : Finset ι) (hR : ∀ c, ∃ r ∈ R, IsoLat S (L c) (L r)) (Q : ℕ)
    (hQ : ∀ r ∈ R, (mulDual S M (L r)).relIndex (dualSub S (L r)) ≠ 0 ∧
      (mulDual S M (L r)).relIndex (dualSub S (L r)) ≤ Q) :
    Fintype.card ι ≤ R.card * Q ^ n := by sorry
