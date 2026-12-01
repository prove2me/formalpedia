-- Prove2me | Theorems.hex_c9.hex_e3.Thm_Panoptic_pq_lt_one_de_desacuerdo
-- name    : Panoptic.pq_lt_one_de_desacuerdo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:56.118448+00:00
-- url     : https://prove2.me/theorems/c9e372a3-e104-5412-b224-64ea1c12193b
-- title:
--   Panoptic: pq lt one de desacuerdo
-- statement:
--   La misma cota, escrita como PQ: el numerador (suma de IoU, cada uno ≤ 1, así
--   que a lo sumo el número de aciertos) sobre el denominador combinado de los dos
--   anotadores. Si discrepan en el recuento, **PQ < 1 pase lo que pase**.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L108-L117
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L108-L117

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]

theorem Panoptic.pq_lt_one_de_desacuerdo (sA sB : ℝ) (m a b tpA tpB : ℕ)
    (hab : a < b) (hA : tpA ≤ a) (hB : tpB ≤ m)
    (hsA : sA ≤ tpA) (hsB : sB ≤ tpB) (hm : 0 < m) :
    (sA + sB) / ((m : ℝ) + ((a : ℝ) + b) / 2) < 1 := by sorry
