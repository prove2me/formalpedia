-- Prove2me | Theorems.hex_75.hex_66.Thm_ElliottHalberstam_sum_conj_char_mul_char
-- name    : ElliottHalberstam.sum_conj_char_mul_char
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:36:04.376475+00:00
-- url     : https://prove2.me/theorems/7566ca12-3755-526f-b1fd-4c0f55a53108
-- title:
--   Orthogonality of Dirichlet characters
-- statement:
--   For $j, j' \in \mathbb{Z}/q\mathbb{Z}$,
--   $$\sum_{\chi \bmod q} \overline{\chi(j')}\,\chi(j) = \begin{cases} \varphi(q) & \text{if } j' \text{ is a unit and } j' = j,\\ 0 & \text{otherwise,}\end{cases}$$
--   the sum running over all Dirichlet characters modulo $q$.
--
--   _Role:_ the orthogonality relation used in Parseval-type identities for characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L195-L209

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_conj_char_mul_char (j' j : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j =
      if IsUnit j' ∧ j' = j then (q.totient : ℂ) else 0 := by sorry
