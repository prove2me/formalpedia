-- Prove2me | Theorems.hex_5e.hex_59.Thm_AgnosticTNS_Aux_UEX_compression_unitary_exists
-- name    : AgnosticTNS.Aux.UEX.compression_unitary_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:02:01.850433+00:00
-- url     : https://prove2.me/theorems/5e59d485-b494-58cf-9591-a55bcaf135ad
-- title:
--   Existence of the compression unitaries ($\Lambda_i\le d^{p_i}$), Algorithm 1
-- statement:
--   This is the existence claim for the compression unitaries in Algorithm 1 (Section 3.2) of Caro–McHugh–Strelchuk: "the required unitary exists because $\Lambda_i\le d^{p_i}=\dim(\mathcal H_{R_i})$".
--
--   1. For $d\ge2$ and $\Lambda\in\mathbb N$, the retained size $p=\max\{1,\lceil\log_d\Lambda\rceil\}$ satisfies
--   $$
--   \Lambda\le d^{\,p}.
--   $$
--   2. Let $E$ be a finite-dimensional complex inner-product space, let $w_1,\dots,w_k\in E$ be orthonormal, and let $V\subseteq E$ be a subspace with $k\le\dim V$. Then there is a unitary $U$ on $E$ with
--   $$
--   U w_j\in V\qquad(j=1,\dots,k).
--   $$
--
--   Applied with $E=\mathcal H_{M_i}$, $\{w_j\}$ an orthonormal basis of the span $W_i$ of the $\Lambda_i$ top eigenvectors of $\hat\sigma_i$, and $V=|0^{|Q_i|}\rangle_{Q_i}\otimes\mathcal H_{R_i}$ of dimension $d^{p_i}\ge\Lambda_i$, this gives the unitary $\tilde U_i$ of line 12 of Algorithm 1. As in the paper, it is obtained by mapping an orthonormal basis of $W_i$ isometrically into $V$ and extending the isometry to a unitary.
--
--   **Formalization Note** Unitaries are linear isometric equivalences `E ≃ₗᵢ[ℂ] E`; $\lceil\log_d\Lambda\rceil$ is `Nat.clog d Λ`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Section 3.2, Algorithm 1 line 12 and the paragraph following it, pp.19-20

import Mathlib

namespace AgnosticTNS.Aux.UEX

theorem compression_unitary_exists (d Λ : ℕ) (hd : 2 ≤ d) :
    Λ ≤ d ^ max 1 (Nat.clog d Λ) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (k : ℕ) (w : Fin k → E), Orthonormal ℂ w → ∀ V : Submodule ℂ E,
        k ≤ Module.finrank ℂ V → ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (w i) ∈ V := by sorry

end AgnosticTNS.Aux.UEX
