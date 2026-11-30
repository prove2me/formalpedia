-- Prove2me | Theorems.hex_88.hex_14.Thm_BramsonQueueing_Instability_service_strong_law
-- name    : BramsonQueueing.Instability.service_strong_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:09.358702+00:00
-- url     : https://prove2.me/theorems/88149851-e1f0-57e0-b6bb-d9738fe43781
-- title:
--   Strong law for exponential service requirements
-- statement:
--   **Strong law for the service requirements of one class.**
--
--   In the random Lu–Kumar network of Bramson, Section 3.1, the successive service requirements $V_k(0),V_k(1),\dots$ at class $k$ are mutually independent exponential random variables with mean $m_k>0$, i.e. $\mathbb P(V_k(n)>x)=e^{-x/m_k}$ for $x\ge0$. Writing $S_k(n)=\sum_{i=0}^{n-1}V_k(i)$ for the total work of the first $n$ visits to class $k$, almost surely
--
--   $$
--   \frac{S_k(n)}{n}\longrightarrow m_k\qquad(n\to\infty).
--   $$
--
--   This is the strong law of large numbers invoked in the proof of Theorem 3.2 (printed page 58), where the sums $S_n$ of the class-2 and class-4 service times satisfy $S_n/n\to m_2+m_4$; it follows by adding the laws for the two classes.
--
--   **Formalization Note.** Classes are indexed $0,\dots,3$ in Lean; $S_k(n)$ is `serviceSum p k n ω`.
-- source:
--   Maury Bramson, Stability of Queueing Networks, LNM 1950 (Springer 2008), Section 3.1, proof of Theorem 3.2, printed p. 58 (S_n/n -> m_2 + m_4 by the strong law)

import Mathlib
import Definitions.hex_42.hex_0c.Def_BramsonQueueing_Instability_LuKumarPrimitives

namespace BramsonQueueing.Instability

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Strong law of large numbers for the exponential service requirements of one class:
almost surely `(V k 0 + ⋯ + V k (n-1)) / n → m k`. -/
theorem service_strong_law {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} (p : LuKumarPrimitives Ω d) (k : Fin 4) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => serviceSum p k n ω / n) atTop (nhds (d.m k)) := by sorry

end BramsonQueueing.Instability
