-- Prove2me | Theorems.hex_6e.hex_b6.Thm_AirrOpenFranklFrontier_list_inj_card_le
-- name    : AirrOpenFranklFrontier.list_inj_card_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-14T06:21:02.92686+00:00
-- url     : https://prove2.me/theorems/6eb6a521-5545-5b56-ac3e-d86dd8b4fcff
-- title:
--   Constructive Injection Bound on Duplicate-Free Lists
-- statement:
--   An injective map from a `Nodup` list `l1` into `l2` implies `l1.length <= l2.length`.
--
--   **Formalization Note** Proved base milestone for AIRR.SCIENCE record `ARR-2026-4Z5PJW5A438FPRNP` (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-4Z5PJW5A438FPRNP, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier

open AirrOpenFranklFrontier

theorem AirrOpenFranklFrontier.list_inj_card_le {α : Type} {l1 l2 : List α} (f : α → α)
    (hnd : l1.Nodup)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) :
    l1.length ≤ l2.length := by sorry
