-- Prove2me | Theorems.hex_4e.hex_b5.Thm_LateralTheory_EtaleFoundations_mul_ev_right
-- name    : LateralTheory.EtaleFoundations.mul_ev_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:00.729476+00:00
-- url     : https://prove2.me/theorems/4eb5e5f2-379e-54e5-ba79-288d4020d264
-- title:
--   Etale Foundations: mul ev right
-- statement:
--   The Etale Foundations construction uses the mul ev right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TAwAssoc0Of.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TAwAssoc0Of.lean#L31-L36

import Definitions.hex_42.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleCochainCupAssocOfCupSpecAndAlexanderWhitney
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_f0.hex_bb.Def_Development_EtaleCohomology_TateTwists_EtaleSimplexSubfaceComposition
import Definitions.hex_d1.hex_df.Def_Development_EtaleCohomology_TateTwists_TAwAssoc0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.mul_ev_right {A B C : Cx R} (P : Pair A B C) {E : Spc} {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) {s k w : ℤ}
    (a : Sec (A.X s) U) (γ : Cochain ((chains R).obj E) B k) (t t' j j' : ℕ) (ht : t = t') (hj : j = j')
    (h : s + (-(t : ℤ) + k) = w) (h' : s + (-(t' : ℤ) + k) = w) (hl : j + t ≤ N) (hl' : j' + t' ≤ N) :
    P.mul U s (-(t : ℤ) + k) w h a (ev γ t _ rfl U (x.sub j t hl)) =
      P.mul U s (-(t' : ℤ) + k) w h' a (ev γ t' _ rfl U (x.sub j' t' hl')) := by sorry
