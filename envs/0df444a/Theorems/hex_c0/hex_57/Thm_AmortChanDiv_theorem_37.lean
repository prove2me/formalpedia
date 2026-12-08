-- Prove2me | Theorems.hex_c0.hex_57.Thm_AmortChanDiv_theorem_37
-- name    : AmortChanDiv.theorem_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:13.355496+00:00
-- url     : https://prove2.me/theorems/c0578564-3713-503d-8586-e9fbc47009e3
-- title:
--   Theorem 37 — environment-seizable channels reduce to state discrimination (corrected: support premise for (265); notation $s\to\alpha$ in (266))
-- statement:
--   For environment-parametrized channels (239)-(240) that are environment seizable (Definition 36), and $\varepsilon\in(0,1)$, $r>0$, $p\in(0,1)$: for every $n\ge1$, $\zeta_n(\varepsilon,N,M)$, $H_n(r,N,M)$, $B_n(r,N,M)$, $\xi_n(p,N,M)$ equal the corresponding $n$-copy state quantities of $\theta^N_E,\theta^M_E$ (260)-(263); and, as limits in $n$, $\zeta(\varepsilon,N,M)=D(\theta^N\|\theta^M)$ (264), $H(r,N,M)=\sup_{\alpha>1}\frac{\alpha-1}\alpha(r-\widetilde D_\alpha(\theta^N\|\theta^M))$ when $\operatorname{supp}\theta^N\subseteq\operatorname{supp}\theta^M$ (265), $B(r,N,M)=\sup_{\alpha\in(0,1)}\frac{\alpha-1}\alpha(r-D_\alpha(\theta^N\|\theta^M))$ (266), $\xi(N,M)=C(\theta^N\|\theta^M)$ (267).
--
--   Differences from the source:
--   - correction: (265) H(r,N,M) = sup_{α>1} ((α−1)/α)(r − D̃_α(θ^N‖θ^M)) without hypothesis → (265) under the premise SuppLE θN θM (supp θ^N ⊆ supp θ^M); the other seven clauses unchanged; reason: if supp θ^N ⊄ supp θ^M then D̃_α(θ^N‖θ^M) = +∞ for all α > 1 and the printed right side is −∞, while H_n(r) ≥ 0 for every n (indeed → 0); same defect and same repair as Theorem 27, whose proof states the support condition (DISPROOF.md)
--   - correction: (266) prints sup_{s∈(0,1)} ((α−1)/α)(r − D_α(θ^N‖θ^M)) → supremum over α ∈ (0,1); reason: notation: no s occurs in the expression; α is the bound variable as in (212) and the Hoeffding bound of [74]
--   - reading: ζ_n(ε,θ^N_E,θ^M_E), H_n, B_n, ξ_n of the environment states (never defined explicitly) → zetaStateN, hanStateN, hoeffStateN, chernStateN: tests 0 ≤ Λ ≤ I on E^{⊗n}; reason: Figure 4 and (249)
--   - encoding: ξ(N,M) in (267) (p-independent by (37)) → limit of chernN p n for the fixed p ∈ (0,1) of the statement; reason: the theorem fixes p ∈ (0,1)
--   - encoding: ζ(…) := lim_{n→∞} ζ_n(…), the limit asserted to exist → Tendsto (fun n => …) atTop (𝓝 value) in EReal; reason: asserts existence and value of the limit at once; +∞ included
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Theorem 37, p. 42

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Theorem 37** (p. 42; corrected: support premise on (265)). For environment-parametrized
channels that are environment seizable (Definition 36), `ε ∈ (0,1)`, `r > 0`, `p ∈ (0,1)`: for every
`n ≥ 1` the four channel quantities equal the `n`-copy state quantities (260)-(263); and
`lim_n ζ_n = D(θ^N‖θ^M)` (264), `lim_n H_n(r) = sup_{α>1}((α−1)/α)(r − D̃_α(θ^N‖θ^M))` when
`supp θ^N ⊆ supp θ^M` (265), `lim_n B_n(r) = sup_{α∈(0,1)}((α−1)/α)(r − D_α(θ^N‖θ^M))` (266),
`lim_n ξ_n(p) = C(θ^N‖θ^M)` (267). -/
theorem theorem_37 [Nonempty a] {e : Type} [Fintype e] [DecidableEq e]
    (P : MatrixMap (a × e) b ℂ) (hP : IsCPTP P) (θN θM : Matrix e e ℂ) (hθN : IsDensity θN)
    (hθM : IsDensity θM)
    (hseize : IsEnvSeizable P θN θM)
    (ε r p : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ n : ℕ, 1 ≤ n →
      zetaN ε n (envParam P θN) (envParam P θM) = zetaStateN ε n θN θM ∧
      hanN r n (envParam P θN) (envParam P θM) = hanStateN r n θN θM ∧
      hoeffN r n (envParam P θN) (envParam P θM) = hoeffStateN r n θN θM ∧
      chernN p n (envParam P θN) (envParam P θM) = chernStateN p n θN θM) ∧
    Tendsto (fun n => zetaN ε n (envParam P θN) (envParam P θM)) atTop (𝓝 (relEnt θN θM)) ∧
    (SuppLE θN θM →
      Tendsto (fun n => hanN r n (envParam P θN) (envParam P θM)) atTop
        (𝓝 (⨆ (α : ℝ) (_ : 1 < α),
          (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - sandwiched α θN θM)))) ∧
    Tendsto (fun n => hoeffN r n (envParam P θN) (envParam P θM)) atTop
      (𝓝 (⨆ (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1),
        (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - petz α θN θM))) ∧
    Tendsto (fun n => chernN p n (envParam P θN) (envParam P θM)) atTop (𝓝 (chernoff θN θM)) := by sorry

end AmortChanDiv
