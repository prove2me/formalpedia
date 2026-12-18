-- Prove2me | Theorems.hex_6d.hex_65.Thm_OneBitRenyi_lemma_3_7
-- name    : OneBitRenyi.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:50.18516+00:00
-- url     : https://prove2.me/theorems/6d65b904-8fb4-56fa-b560-df79406aef80
-- title:
--   Lemma 3.7 — realification $\rho^R$ of a strongly convergent unitary sequence is orthogonal and strongly convergent
-- statement:
--   Let $G$ be a discrete group and $\rho_n:G\to U(m_n)$ unitary representations strongly converging to $\lambda_G$. Then the realifications $\rho_n^R(g)=\begin{pmatrix}\Re\rho_n(g)&-\Im\rho_n(g)\\ \Im\rho_n(g)&\Re\rho_n(g)\end{pmatrix}$ lie in $O(2m_n)$. They form representations: $\rho_n^R(e)=I$ and $\rho_n^R(gh)=\rho_n^R(g)\rho_n^R(h)$. They also strongly converge to $\lambda_G$.
--
--   Differences from the source:
--   - encoding: $\rho_n^R\in O(2m_n)$ strongly converges → membership in `orthogonalGroup (Fin m_n ⊕ Fin m_n) ℝ`, multiplicativity, and `StronglyConverges` of the complexified matrices; reason: Definition 3.4 is for unitary representations; $O(2m_n)\subset U(2m_n)$ as the paper uses it
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Lemma 3.7, p. 9

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open Matrix Filter Topology
open scoped ComplexOrder

namespace OneBitRenyi

/-- **Lemma 3.7** (realification preserves strong convergence), arXiv:2609.18747v1, p. 9. Let `G`
be a discrete group and `ρ_n : G → U(m_n)` unitary representations strongly converging to `λ_G`.
Then the realifications `ρ_n^R(g) = [[Re ρ_n(g), −Im ρ_n(g)], [Im ρ_n(g), Re ρ_n(g)]]` are
representations of `G` by real orthogonal `2m_n × 2m_n` matrices, and they strongly converge to
`λ_G` (viewed as complex matrices). -/
theorem lemma_3_7 {Γ : Type*} [Group Γ] (m : ℕ → ℕ)
    (ρ : ∀ n, Γ →* Matrix.unitaryGroup (Fin (m n)) ℂ)
    (hρ : StronglyConverges (fun n g => (ρ n g).1)) :
    (∀ n g, realify (ρ n g).1 ∈ Matrix.orthogonalGroup (Fin (m n) ⊕ Fin (m n)) ℝ) ∧
    (∀ n, realify (ρ n 1).1 = 1 ∧
      ∀ g g' : Γ, realify (ρ n (g * g')).1 = realify (ρ n g).1 * realify (ρ n g').1) ∧
    StronglyConverges (fun n g => cplx (realify (ρ n g).1)) := by sorry

end OneBitRenyi
