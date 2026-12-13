-- Prove2me | Theorems.hex_4e.hex_49.Thm_Erdos910_Rudin_exists_countable_cover
-- name    : Erdos910.Rudin.exists_countable_cover
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:36.061409+00:00
-- url     : https://prove2.me/theorems/4e49bb96-6d60-546a-b4ab-4944cd1bc67a
-- title:
--   A segment meets an open set in countably many components
-- statement:
--   Let $g$ be continuous on $[\alpha, \beta]$ with $g([\alpha, \beta]) \subseteq Y$ and let $O$ be open. Then there is a countable $T \subseteq Y \cap O$ such that every $g(x) \in O$ lies in the connected component of $Y \cap O$ of some $t \in T$.
--
--   _Role:_ the countability argument of Rudin 1.5 (b).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L86-L134

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
variable {Z : Type*} [TopologicalSpace Z]

theorem Erdos910.Rudin.exists_countable_cover {g : ℝ → Z} {α β : ℝ} (hg : ContinuousOn g (Icc α β))
    {Y O : Set Z} (hY : g '' Icc α β ⊆ Y) (hO : IsOpen O) :
    ∃ T : Set Z, T.Countable ∧ T ⊆ Y ∩ O ∧
      ∀ x ∈ Icc α β, g x ∈ O → ∃ t ∈ T, g x ∈ connectedComponentIn (Y ∩ O) t := by sorry
