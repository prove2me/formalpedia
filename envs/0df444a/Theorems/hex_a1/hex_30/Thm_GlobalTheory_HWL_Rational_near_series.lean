-- Prove2me | Theorems.hex_a1.hex_30.Thm_GlobalTheory_HWL_Rational_near_series
-- name    : GlobalTheory.HWL.Rational.near_series
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:18:54.528622+00:00
-- url     : https://prove2.me/theorems/a130c356-4187-5b60-b86b-ebf3023d2363
-- title:
--   Rational: near series
-- statement:
--   The Rational construction uses the near series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicClosed.lean#L160-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicClosed.lean#L160-L195

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
variable {O : Type} [CommRing O] {n : ℕ}

theorem GlobalTheory.HWL.Rational.near_series (ι : B →+* R) (io : LetA O n →+* B) (hu : IsUnit (ι (io letπ)))
    (h0 : ∀ c : ZMod n → O, Near ι p (ι (io letπ)) 1 (ι (io fun i => PowerSeries.C (c i))) →
      ∀ i, (p : O) ∣ c i) (m : ℕ) :
    ∀ a : LetA O n, Near ι p (ι (io letπ)) m (ι (io a)) →
      ∃ a1 a2 : LetA O n, a = letπ ^ m * a1 + (p : LetA O n) * a2 := by sorry
