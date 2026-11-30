-- Prove2me | Theorems.hex_83.hex_ca.Thm_GlobalTheory_StdGrid_interlace_half
-- name    : GlobalTheory.StdGrid.interlace_half
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:11:27.186181+00:00
-- url     : https://prove2.me/theorems/83cad238-60ab-5673-ae1f-84fdc86fa82d
-- title:
--   Std Grid: interlace half
-- statement:
--   The Std Grid construction uses the interlace half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InterlaceHalf.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InterlaceHalf.lean#L68-L81

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InterlaceHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S.ThB
open GlobalTheory GlobalTheory.StdGrid

theorem GlobalTheory.StdGrid.interlace_half {k r : ℕ} {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ}
    (hl : ∀ a, ∃ m : ℤ, lam a - (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ))
    (hu : ∀ i ∈ Finset.Icc 1 k, ∃ a : ℤ, u i = (a : ℝ) + ((k : ℝ) - 1) / 2)
    (hI : Formalism.MainNotions.S.InterlaceS (k := k) (by omega) (fun i => u (i.val + 1)) lam)
    (s : Fin (2 * r + k + 1)) (hs : s.val + 2 ≤ k) :
    lam s + 1 / 2 ≤ u (s.val + 1) ∧ u (s.val + 2) + 1 / 2 ≤ lam s := by sorry
