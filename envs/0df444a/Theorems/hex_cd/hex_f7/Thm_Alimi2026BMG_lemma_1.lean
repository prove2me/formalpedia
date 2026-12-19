-- Prove2me | Theorems.hex_cd.hex_f7.Thm_Alimi2026BMG_lemma_1
-- name    : Alimi2026BMG.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:46.815548+00:00
-- url     : https://prove2.me/theorems/cdf77df1-f651-5511-ac76-9c9845228760
-- title:
--   Lemma 1: a nontrivial equilibrium gives a one-location equilibrium of the cheapest agents
-- statement:
--   If some pure Nash equilibrium has an agent away from home, then there are a regular location l and a pure Nash equilibrium in which every agent is at l or at home, some agent is at l, and the agents at l are, within each type, the cheapest ones for l: an agent at l never pays more at l than an agent of the same type at home.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Lemma 1

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem lemma_1 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G)
    (hne : ∃ s : A → L, IsPNE G s ∧ ∃ a, s a ≠ G.home) :
    ∃ l : L, l ≠ G.home ∧ ∃ s : A → L, IsPNE G s ∧ (∃ a, s a = l) ∧
      (∀ a, s a = l ∨ s a = G.home) ∧
      ∀ a a', G.isBaker a = G.isBaker a' → s a' = l → s a = G.home → G.p a' l ≤ G.p a l := by
  sorry

end Alimi2026BMG
