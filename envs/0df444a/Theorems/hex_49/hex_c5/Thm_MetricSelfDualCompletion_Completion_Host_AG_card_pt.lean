-- Prove2me | Theorems.hex_49.hex_c5.Thm_MetricSelfDualCompletion_Completion_Host_AG_card_pt
-- name    : MetricSelfDualCompletion.Completion.Host.AG.card_pt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:14:56.309772+00:00
-- url     : https://prove2.me/theorems/49c5a25a-d245-46ee-8202-568528c9d649
-- title:
--   Number of good points: $240\cdot 16^h$
-- statement:
--   Number of good rational points on the height-$h$ second Garcia–Stichtenoth tower over $\mathbb F_{256}$ (with $q=16$).
--
--   For $h\ge 0$, a good point is a tuple $p=(p_0,\dots,p_h)\in\mathbb F_{256}^{h+1}$ with
--   $$p_0^{16}+p_0\neq 0,\qquad p_{i+1}^{16}+p_{i+1}=\frac{p_i^{16}}{p_i^{15}+1}\quad(0\le i<h).$$
--   The number of good points is
--   $$\#\{\text{good points of height } h\}=240\cdot 16^{h}.$$
--
--   This is the length $n=240\cdot16^h$ of the explicit AG codes built on these points: the first coordinate ranges over the $240$ elements of $\mathbb F_{256}\setminus\mathbb F_{16}$, and each further coordinate has exactly $16$ choices, because $y\mapsto y^{16}+y$ maps $\mathbb F_{256}$ onto $\mathbb F_{16}$ with kernel $\mathbb F_{16}$, while $p^{16}/(p^{15}+1)=N(p)/\mathrm{Tr}(p)$ lies in $\mathbb F_{16}^{\times}$ for $p\notin\mathbb F_{16}$.
--
--   **Formalization Note.** Good points are the subtype `Pt h` of `Fin (h+1) → F256` from the definition module `MetricSelfDualCompletion_Completion_Host_AGRows`.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996) 248–273, second tower over F_{q^2} (q=16): splitting of the places x0=β, β ∉ F_q (Lemma 3.9 / Thm 2.10)

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding
theorem card_pt (h : ℕ) : Fintype.card (Pt h) = 240 * 16 ^ h := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
