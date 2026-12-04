-- Prove2me | Theorems.hex_5a.hex_f3.Thm_GlobalTheory_HWL_Rational_near_closed
-- name    : GlobalTheory.HWL.Rational.near_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:27:00.949088+00:00
-- url     : https://prove2.me/theorems/5af3a608-ef8d-5b17-a37c-c656056750b1
-- title:
--   Rational: near closed
-- statement:
--   The Rational construction uses the near closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicClosed.lean#L202-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicClosed.lean#L202-L257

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

theorem GlobalTheory.HWL.Rational.near_closed (ι : B →+* R) (io : LetA O n →+* B) (al : LetA O n →+* E) (j : E →+* R)
    (hj : ∀ a, j (al a) = ι (io a)) (hu : IsUnit (ι (io letπ)))
    (hd : ∀ e, ∃ a m r, e * al (letπ ^ m) - al a = (p : E) * r)
    (hnear : ∀ x : R, (∀ m, Near ι p (ι (io letπ)) m x) → ∃ r, x = (p : R) * r)
    (h0 : ∀ c : ZMod n → O, Near ι p (ι (io letπ)) 1 (ι (io fun i => PowerSeries.C (c i))) →
      ∀ i, (p : O) ∣ c i) (x : R) (hx : ∀ m, ∃ e, Near ι p (ι (io letπ)) m (x - j e)) :
    ∃ e r, x - j e = (p : R) * r := by sorry
