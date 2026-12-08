-- Prove2me | Theorems.hex_4c.hex_93.Thm_EnvyFreeCakeCore_cut_and_choose_envy_free
-- name    : EnvyFreeCakeCore.cut_and_choose_envy_free
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:06:32.740891+00:00
-- url     : https://prove2.me/theorems/4c93190f-c9de-51d9-94a3-31ccc5256f77
-- title:
--   Cut and choose envy free: Theorem 1 (Universal 2-Agent Cut-and-Choose Envy-Freeness):
-- statement:
--   Theorem 1 (Universal 2-Agent Cut-and-Choose Envy-Freeness):
--       For ANY integer valuations v1_A, v1_B (agent 1) and v2_A, v2_B (agent 2)
--       on a bipartition (A, B) where agent 1 cuts equally (v1_A = v1_B):
--       assigning agent 2 their preferred piece and agent 1 the remaining piece
--       yields an EXACT envy-free allocation for BOTH agents!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EnvyFreeCakeCore.cut_and_choose_envy_free` from `lean/EnvyFreeCakeCore.lean` (`ARR-2026-1MTAKEP0F086AS8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Envy-Free Cake-Cutting for Five Agents", AIRR.SCIENCE record ARR-2026-1MTAKEP0F086AS8D, https://airr.science/papers/ARR-2026-1MTAKEP0F086AS8D/ (DOI: 10.5281/zenodo.24651619) â€” lean/EnvyFreeCakeCore.lean#L11-L23

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem EnvyFreeCakeCore.cut_and_choose_envy_free (v1A v1B v2A v2B : Int) (hcut : v1A = v1B) :
    ∃ (a1 a2 b1 b2 : Int),
      ((a1 = v1A ∧ a2 = v2B ∧ b1 = v1B ∧ b2 = v2A) ∨
       (a1 = v1B ∧ a2 = v2A ∧ b1 = v1A ∧ b2 = v2B)) ∧
      b1 ≤ a1 ∧ b2 ≤ a2 := by sorry
