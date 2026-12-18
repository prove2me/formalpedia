-- Prove2me | Theorems.hex_85.hex_2a.Thm_PersuadeLearn_lemma_9
-- name    : PersuadeLearn.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:07.782557+00:00
-- url     : https://prove2.me/theorems/852a8cdb-d85d-5a01-8c90-c193b3a65346
-- title:
--   Lemma 9 — domination is closed under addition
-- statement:
--   Let $\psi,\psi',\mu,\mu'$ be positive finite measures supported on a countable set $C\subseteq[0,1]$. If $\psi\preceq_D\mu$ and $\psi'\preceq_D\mu'$ then $\psi+\psi'\preceq_D\mu+\mu'$.
--
--   Differences from the source:
--   - generalization: measures on a discrete grid Γ → measures supported on any countable set C ⊆ [0,1]; reason: a grid's point set is countable; the proof only uses discreteness of the supports
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 9, p. 24 (PDF 24); proof p. 25

import Mathlib
import Definitions.hex_d8.hex_1f.Def_PersuadeLearn_Domination

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 9 (arXiv:2407.13964v1, Lemma 9, p. 24 (PDF 24); proof p. 25). If `ψ ⪯_D μ` and
`ψ' ⪯_D μ'` for positive measures `μ, μ', ψ, ψ'` on a discrete grid, then
`ψ + ψ' ⪯_D μ + μ'`.

**Formalization Note.** "On a discrete grid `Γ`" is stated as: the four measures are finite and
supported on a countable set `C ⊆ [0, 1]` (a grid's point set is countable). The kernels `φ, ρ`
in `⪯_D` are kernels on `[0, 1]`. -/
theorem lemma_9 (C : Set Belief) (hC : C.Countable) (ψ ψ' μ μ' : Measure Belief)
    [IsFiniteMeasure ψ] [IsFiniteMeasure ψ'] [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hψ : ψ Cᶜ = 0) (hψ' : ψ' Cᶜ = 0) (hμ : μ Cᶜ = 0) (hμ' : μ' Cᶜ = 0)
    (h : DomLE ψ μ) (h' : DomLE ψ' μ') : DomLE (ψ + ψ') (μ + μ') := by sorry

end PersuadeLearn
