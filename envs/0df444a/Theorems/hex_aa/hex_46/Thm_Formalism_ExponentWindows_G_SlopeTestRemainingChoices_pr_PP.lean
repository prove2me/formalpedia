-- Prove2me | Theorems.hex_aa.hex_46.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_PP
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_PP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:26:10.569734+00:00
-- url     : https://prove2.me/theorems/aa461009-e6ff-572d-9314-9000a7a6e484
-- title:
--   Slope Test Remaining Choices: pr PP
-- statement:
--   The Slope Test Remaining Choices construction uses the pr PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L1031-L1037
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L1031-L1037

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_PP (R : LevelModel S LL Ks Δ D) (u : Oˣ) (hu : R.HasU u) (s : ℕ) (hs : s < ell) (ℓ E : ℕ)
    (JS : Finset ℤ) (e : S.Lv) :
    R.pr s (Formalism.ExponentWindows.E.polyAct (PPoly u ℓ E JS) (S.gE s) e) =
      (R.lev s).pAct (PPoly (R.lev s).u ℓ E JS) (R.pr s e) := by sorry
