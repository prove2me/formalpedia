-- Prove2me | Theorems.hex_6d.hex_91.Thm_UnifiedStrongConverse_lemma_3
-- name    : UnifiedStrongConverse.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:27.129092+00:00
-- url     : https://prove2.me/theorems/6d91d398-52f5-51f3-af59-965d715f9785
-- title:
--   Lemma 3 — Holevo-like bound $K^{(c)}(X;Y)\le K^{(c)}(M;B^n)_\rho$
-- statement:
--   Let $D$ be a generalized divergence with Properties 1 and 2. For any cq state $\rho^{MB'}=\sum_xP_X(x)|x\rangle\langle x|\otimes\tau_x$ (with $\tau_x=N^{\otimes n}(\rho_x)$ and $B'=B^n$ for any $n$) and any POVM $\{\Lambda_y\}$ on $B'$: $K^{(c)}(X;Y)\le K^{(c)}(M;B')_\rho$ (31), where $P_{XY}(x,y)=P_X(x)\mathrm{Tr}\,\Lambda_y\tau_x$ and $K^{(c)}(X;Y)$ is (26).
--
--   Differences from the source:
--   - generalization: for any $n$ and the channel outputs $N^{\otimes n}(\rho_x)$ (proved for $n=1$, "the extension to any $n$ is straightforward") → any cq state with arbitrary states $\tau_x$ on any finite $B'$; reason: the proof never uses the channel structure; $\tau_x=N^{\otimes n}(\rho_x)$, $B'=B^n$ is the source's case
--   - encoding: real-valued divergence $D$ and infima $K$ → values in `EReal` ($[-\infty,+\infty]$); reason: Rényi divergences and the infima can be $\pm\infty$; Lean convention, same instances
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 3, p. 6, Eq. (31)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 3** (Holevo-like bound for `K^(c)`; arXiv:1205.1712v3, Lemma 3, p. 6, Eq. (31)). For a
generalized divergence with Properties 1 and 2, any cq state `ρ^{MB'} = Σ_x P_X(x)|x⟩⟨x| ⊗ τ_x`
(`τ_x = N^{⊗n}(ρ_x)` with `B' = B^n` for any `n`) and any POVM `{Λ_y}` on `B'`:
`K^(c)(X;Y) ≤ K^(c)(M;B')_ρ`, where `P_{XY}(x,y) = P_X(x) Tr Λ_y τ_x` and `K^(c)(X;Y)` is (26). -/
theorem lemma_3 (D : GenDiv) (hD1 : Prop1 D) (hD2 : Prop2 D)
    {X Y B' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B']
    [DecidableEq B'] (P : X → ℝ) (hP : IsProbVec P) (τ : X → Matrix B' B' ℂ)
    (hτ : ∀ x, IsDensity (τ x)) (Λ : Y → Matrix B' B' ℂ) (hΛ : ∀ y, (Λ y).PosSemidef)
    (hΛ1 : ∑ y, Λ y = 1) :
    KcCl D (fun x y => P x * (Λ y * τ x).trace.re) ≤ Kc D (cqState P τ) := by sorry

end UnifiedStrongConverse
