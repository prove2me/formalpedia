-- Prove2me | Theorems.hex_ac.hex_cd.Thm_Panoptic_umbral_exacto
-- name    : Panoptic.umbral_exacto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:57.028168+00:00
-- url     : https://prove2.me/theorems/accdec33-9c56-5fac-b558-b1fc692be46c
-- title:
--   Panoptic: umbral exacto
-- statement:
--   **El umbral 1/2 es exacto.**
--
--   Por encima, el emparejamiento contra anotaciones disjuntas es único; en 1/2 hay
--   contraejemplo. Dicho de una vez: `1/2` es el ínfimo de los umbrales que hacen
--   del emparejamiento una función parcial, y la métrica publicada depende de ello
--   sin decirlo.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticUmbral.lean#L64-L70
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticUmbral.lean#L64-L70

import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Definitions.hex_94.hex_99.Def_PanopticUmbral
set_option autoImplicit true
open Panoptic
open Finset

theorem Panoptic.umbral_exacto :
    (∀ (P A B : Finset ℕ), Disjoint A B → (1 : ℝ) / 2 < iou P A → (1 : ℝ) / 2 < iou P B → False)
    ∧ ¬ (∀ (P A B : Finset ℕ), Disjoint A B → (1 : ℝ) / 2 ≤ iou P A → (1 : ℝ) / 2 ≤ iou P B → False) := by sorry
