-- Prove2me | Theorems.hex_4c.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_eq_fr
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.eq_fr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:05:29.263694+00:00
-- url     : https://prove2.me/theorems/4cf4861b-67ab-54cc-a477-2c6c5555e9fd
-- title:
--   Dd G: eq fr
-- statement:
--   The Dd G construction uses the eq fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L104-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L104-L128

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)

theorem Formalism.MainNotions.Proposition5Numerics.DdG.eq_fr (hgap : ∀ j : ℤ, ∀ i, ∀ x : ℤ, i + 1 < r → Fr.fr j i < x → x < Fr.fr j (i + 1) → posOf n' x ∉ Fr.TT)
    (hr : 1 ≤ r) (a x : ℤ) (h0 : Fr.fr a 0 ≤ x) (h1 : x ≤ Fr.fr a (r - 1)) (hx : posOf n' x ∈ Fr.TT) :
    ∃ i, i < r ∧ x = Fr.fr a i := by sorry
