-- Prove2me | Theorems.hex_64.hex_3f.Thm_HodgeChi_chi_general
-- name    : HodgeChi.chi_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:05.309518+00:00
-- url     : https://prove2.me/theorems/643f92b3-907e-5e4d-977a-dd79352c1a23
-- title:
--   Hodge Chi: chi general
-- statement:
--   LA FÓRMULA UNIFICADA, GENERAL (para TODO n, no solo n=2,3,4). El polinomio de
--       χ (multiplicado por d, es decir `(1−d)^{n+2} − 1 + (n+2)d`) es exactamente la
--       cola binomial `∑_{k≥2} C(n+2,k)(−d)^k`. Los dos términos de orden bajo del
--       binomio (el 1 y el −(n+2)d) se cancelan con el −1 y el +(n+2)d — por eso χ es
--       un polinomio genuino sin término constante ni lineal. Demostrado con el teorema
--       del binomio (`add_pow`) y pelando los dos primeros sumandos. Es la instancia
--       n=2,3,4 (chi_n*_cerrada) elevada a teorema para todo n.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L47-L58
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L47-L58

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chi_general (d : ℚ) (n : ℕ) :
    (1 - d) ^ (n + 2) - 1 + ((n : ℚ) + 2) * d
      = ∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 2) : ℚ) * (-d) ^ (k + 2) := by sorry
