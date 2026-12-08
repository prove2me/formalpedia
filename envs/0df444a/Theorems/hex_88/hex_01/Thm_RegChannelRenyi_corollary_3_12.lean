-- Prove2me | Theorems.hex_88.hex_01.Thm_RegChannelRenyi_corollary_3_12
-- name    : RegChannelRenyi.corollary_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:15:50.947497+00:00
-- url     : https://prove2.me/theorems/8801aabc-4354-5b38-bb91-492f4a475f34
-- title:
--   Corollary 3.12: for confined ρ, q_s(T,ρ) ≤ n C_0(E,F) + log 2 + s K² n²/(2(1−s)) for (E^{⊗n},F^{⊗n}), K = D_max(E‖F) + 3
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$, $s\in(0,1)$, $K=D_{\max}(E\|F)+3$ and $n\in\mathbb N$, $n\ge1$. For a finite reference $R$ and a test $T>0$ on $R\otimes B^{\otimes n}$, let $\rho\in S(R\otimes A^{\otimes n})$ be confined to width $L\in[0,n]$ for $\log((F^*_R)^{\otimes n}(T))$. Then $q_s(T,\rho)\le nC_0(E,F)+\log2+\frac{sK^2n^2}{2(1-s)}$ (103), where $q_s$ corresponds to $(E^{\otimes n},F^{\otimes n})$; values in $[-\infty,+\infty]$.
--
--   Differences from the source:
--   - reading: n ∈ ℕ → n ≥ 1; reason: the corollary is applied with n = ⌈L⌉ ≥ 1 and (8) regularizes over n ≥ 1
--   - encoding: (F*_R)^{⊗n}(T) → (I_R ⊗ F^{⊗n})*(T); reason: the adjoint of the extended tensor power is the tensor power of the adjoints
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: channel D_max(E‖F) → D_max(J_E‖J_F) of the unnormalized Choi matrices; reason: the paper's identity D_max(E‖F) = D_max(J_E‖J_F) (p. 3)
--   - encoding: L ∈ [0, n] → L ≤ n, and L ≥ 0 inside the confinement predicate (Definition 3.9); reason: same condition
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Corollary 3.12, p. 11

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Corollary 3.12 (arXiv:2609.29885v1, p. 11): for `E, F ∈ CPTP(A,B)`, `s ∈ (0,1)`,
`K = D_max(E‖F) + 3`, `n ∈ ℕ`, a finite reference `R`, a test `T > 0` on `R ⊗ B^{⊗n}` and a state
`ρ` confined to width `L ∈ [0, n]` for `log((F*_R)^{⊗n}(T))`,
`q_s(T,ρ) ≤ n C_0(E,F) + log 2 + s K² n² / (2(1−s))` (103), `q_s` for `(E^{⊗n}, F^{⊗n})`. -/
theorem corollary_3_12 {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) (hn : 1 ≤ n)
    (T : Matrix (r × (Fin n → b)) (r × (Fin n → b)) ℂ) (hT : T.PosDef)
    (ρ : Matrix (r × (Fin n → a)) (r × (Fin n → a)) ℂ) (hρ : IsDensity ρ) (L : ℝ)
    (hLn : L ≤ n) (hconf : IsConfined ρ (mlog (adjointMap (idTensor r (tensorPow F n)) T)) L) :
    let K : EReal := channelDmax E F + 3
    ((qfun (tensorPow E n) (tensorPow F n) s T ρ : ℝ) : EReal) ≤
      ((n : ℝ) : EReal) * Cvar E F 0 + ((Real.log 2 : ℝ) : EReal) +
        ((s * (n : ℝ) ^ 2 / (2 * (1 - s)) : ℝ) : EReal) * (K * K) := by sorry

end RegChannelRenyi
