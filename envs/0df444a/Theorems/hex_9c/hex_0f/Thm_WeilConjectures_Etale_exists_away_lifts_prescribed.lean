-- Prove2me | Theorems.hex_9c.hex_0f.Thm_WeilConjectures_Etale_exists_away_lifts_prescribed
-- name    : WeilConjectures.Etale.exists_away_lifts_prescribed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:06.897353+00:00
-- url     : https://prove2.me/theorems/9c0fe1b4-bf2f-5649-bb6a-74d21be0857e
-- title:
--   Simultaneous lifting of finitely many germs to a basic open, with prescribed lifts
-- statement:
--   Let $R$ be a commutative ring, $p$ a prime, $(u_i)_{i\in\iota}$ a finite family in $R_p$, $P$ a predicate on $\iota$ and $a_i\in R$ with $a_i\mapsto u_i$ in $R_p$ whenever $P(i)$. Then there are $s\in R\setminus p$ and $v_i\in R_s$ mapping to $u_i$ in $R_p$ (`chartAwayToStalk`), with $v_i=v_j$ whenever $u_i=u_j$, and $v_i$ the image of $a_i$ whenever $P(i)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.6 and its proof, p. 356; the simultaneous lifting by localization used there is an auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_c5.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterCommonOpen

open WeilConjectures
set_option autoImplicit false
open WeilConjectures.PoincareDuality.TraceFK (chartAwayToStalk)

theorem WeilConjectures.Etale.exists_away_lifts_prescribed {R : Type} [CommRing R] (p : PrimeSpectrum R) {ι : Type} [Finite ι]
    (u : ι → Localization.AtPrime p.asIdeal) (P : ι → Prop) (a : ι → R)
    (ha : ∀ i, P i → algebraMap R (Localization.AtPrime p.asIdeal) (a i) = u i) :
    ∃ (s : R) (hs : s ∉ p.asIdeal) (v : ι → Localization.Away s),
      (∀ i, chartAwayToStalk p s hs (v i) = u i) ∧ (∀ i j, u i = u j → v i = v j) ∧
      ∀ i, P i → v i = algebraMap R (Localization.Away s) (a i) := by sorry
