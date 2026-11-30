-- Prove2me | Theorems.hex_b2.hex_4b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_iter
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_iter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:04.796107+00:00
-- url     : https://prove2.me/theorems/b24b583b-0e07-45f2-b81d-77f00cb336ff
-- title:
--   Slope Test Remaining Choices: pr iter
-- statement:
--   The Slope Test Remaining Choices construction uses the pr iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L1013-L1018
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L1013-L1018

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_iter (R : LevelModel S LL Ks Δ D) (s : ℕ) (hs : s < ell) (k : ℕ) (e : S.Lv) :
    R.pr s ((⇑(S.gE s))^[k] e) = (⇑((R.lev s).γ (D := D)))^[k] (R.pr s e) := by sorry
