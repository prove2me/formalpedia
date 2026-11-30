-- Prove2me | Theorems.hex_63.hex_8f.Thm_PvsNP_low_weight_probe_unit
-- name    : PvsNP.low_weight_probe_unit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:26:24.044311+00:00
-- url     : https://prove2.me/theorems/638f0099-4190-568a-ac0a-69e267583a05
-- title:
--   A truncated Boolean symmetric polynomial interpolates a unit probe
-- statement:
--   Over the binary field, fix a target mask and multiply its squarefree monomial by the sum of all disjoint squarefree monomials whose total degree with the target is at most the degree limit. Its value at any probe of weight at most the limit is one exactly at the target mask.
-- source:
--   Sparse probe completions for relative-degree-restricted minimum circuit size.

import Mathlib

theorem PvsNP.low_weight_probe_unit {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) (target probe : Finset I) (small : probe.card ≤ r) :
    (if target ⊆ probe then
      ∑ u ∈ ((Finset.univ \ target).powerset.filter (fun u => u.card ≤ r - target.card)),
        (if u ⊆ probe then (1 : ZMod 2) else 0)
     else 0) = (if probe = target then 1 else 0) := by sorry
