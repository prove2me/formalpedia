-- Prove2me | Theorems.hex_7f.hex_92.Thm_RamanujanLostNotebook_PartI_entry_14_4_1
-- name    : RamanujanLostNotebook.PartI.entry_14_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:21.6022+00:00
-- url     : https://prove2.me/theorems/7f92c759-c79a-400f-9c43-eeb1ffe735b0
-- title:
--   Upper-endpoint integral for the Rogers–Ramanujan fraction
-- statement:
--   For real 0<q<1, the continued fraction R(q) converges to q^(1/5)H(q)/G(q), and R(q)=((√5−1)/2)exp(−(1/5)∫_q^1 f(−t)⁵/f(−t⁵) dt/t). The integral converges and the denominators are nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.4.1, p. 323, eq. (14.4.1).

import Mathlib
import Definitions.hex_fc.hex_b8.Def_RamanujanLostNotebook_PartI_ch14_ch14CFDen
import Definitions.hex_45.hex_38.Def_RamanujanLostNotebook_PartI_ch14_ch14R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_4_1 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (rrG (q : ℂ)).re ≠ 0 ∧
    Filter.Tendsto (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1)
      Filter.atTop (nhds (ch14R q)) ∧
    (∀ t : ℝ, t ∈ Set.Ioo q 1 → (eulerF ((t : ℂ) ^ 5)).re ≠ 0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => (eulerF (t : ℂ)).re ^ 5 / ((eulerF ((t : ℂ) ^ 5)).re * t)) (Set.Ioo q 1) ∧
    ch14R q = (Real.sqrt 5 - 1) / 2 *
      Real.exp (-(1 / 5 : ℝ) * ∫ t in Set.Ioo q 1, (eulerF (t : ℂ)).re ^ 5 / ((eulerF ((t : ℂ) ^ 5)).re * t)) := by sorry
end RamanujanLostNotebook.PartI
