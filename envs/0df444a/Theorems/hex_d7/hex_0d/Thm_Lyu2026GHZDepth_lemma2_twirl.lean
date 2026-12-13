-- Prove2me | Theorems.hex_d7.hex_0d.Thm_Lyu2026GHZDepth_lemma2_twirl
-- name    : Lyu2026GHZDepth.lemma2_twirl
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:51.511884+00:00
-- url     : https://prove2.me/theorems/d70dc53d-39c4-55e5-85f9-3f360a798cdf
-- title:
--   Lemma 2: the twirl keeps the diagonal and the two GHZ coherences
-- statement:
--   For N >= 1, the twirl of sigma has entry sigma(u,v) when u = v or {u,v} = {0^N,1^N}, and 0 otherwise.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Lemma 2

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem lemma2_twirl {N : ℕ} (hN : 1 ≤ N) (σ : Op N) (u v : Str N) :
    twirl σ u v =
      if u = v ∨ (u = zeroStr N ∧ v = oneStr N) ∨ (u = oneStr N ∧ v = zeroStr N) then σ u v
      else 0 := by
  sorry

end Lyu2026GHZDepth
