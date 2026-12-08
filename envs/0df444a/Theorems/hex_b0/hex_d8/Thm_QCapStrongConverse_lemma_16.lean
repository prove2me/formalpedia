-- Prove2me | Theorems.hex_b0.hex_d8.Thm_QCapStrongConverse_lemma_16
-- name    : QCapStrongConverse.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:36.136304+00:00
-- url     : https://prove2.me/theorems/b0d843c4-1320-5c5e-969c-dd7a5e5de974
-- title:
--   Lemma 16 — convexified relative-entropy bound on $E_{sc,eg}(r,\mathcal N)$
-- statement:
--   With the state domains of Lemma 15 (all $\omega=(\mathrm{id}_R\otimes\mathcal L\circ\mathcal N)(\psi_{RA})$, $R=A$, with local channels $\mathcal L:B\to B'$, and states $\tau_{RB'}$ with $\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\omega$) and every rate $r\ge0$,
--   $$E_{sc,eg}(r,\mathcal N)\le\sup_{0<s<1}\Big\{sr-\sup_{\omega,\tau}\big[-sH(R|B')_\tau-D(\tau\|\omega)\big]\Big\}.\qquad(C6)$$
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the bound $E_{sc,eg}(r,\mathcal N)\le X$ for the limit (22) → the sequence $-\frac1n\log F^\star_{eg}(n,r)$ converges to some $E$ with $E\le X$; reason: $E_{sc,eg}$ is defined as this limit, whose existence (Eqs. (22)-(23)) the paper establishes before using it; stating the existence with the bound avoids a junk value
--   - encoding: $D(\tau\|\omega)=\mathrm{Tr}[\tau(\log\tau-\log\omega)]$, $+\infty$ off support → `relEnt τ ω` (real, logarithms on the support) together with the hypothesis $\mathrm{supp}\,\tau\subseteq\mathrm{supp}\,\omega$; reason: the paper only evaluates $D(\tau\|\omega)$ under this support condition, where the two agree
--   - encoding: a decoder / local channel (CPTP map) → `KrausChannel X Y`: finitely many Kraus operators with $\sum_j K_j^\dagger K_j=1$, acting as $\sum_j (1_R\otimes K_j)\rho(1_R\otimes K_j)^\dagger$ on a reference; reason: every finite-dimensional CPTP map has such a Kraus form
--   - reading: Lemma 16 states no range of $r$ → every rate $r\ge0$; reason: 'with the state domains of Lemma 15' inherits only the state domains; rates are nonnegative throughout, since $E_{sc,eg}(r,\mathcal N)$ is defined for $r\ge0$ (Eqs. (22)-(23), Theorem 5); at $r=0$ both sides equal $0$
--   - encoding: local channels $B\to B'$ with an arbitrary finite output system → outputs $B'=$ `Fin d`, $d\in\mathbb N$; reason: every finite system is isomorphic to some `Fin d` and the quantities are invariant under relabelling; this avoids a supremum over a universe of types
--   - encoding: the inner $\sup_{\omega,\tau}$ → `sSup` of the set of values $-sH(R|B')_\tau-D(\tau\|\omega)$ over admissible $(d,\psi,\mathcal L,\tau)$; reason: the set is nonempty ($\tau=\omega$) and bounded above by $s\log\dim R$, so the real supremum is the paper's
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 16, p. 24, Eq. (C6)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 16 (Convexified relative-entropy bound).** arXiv:2609.08998v1, Lemma 16, p. 24,
Eq. (C6). With the state domains of Lemma 15 (all `ω = (id_R ⊗ ℒ ∘ 𝒩)(ψ_RA)` with `R = A`, local
channels `ℒ : B → B′` with any finite output system, here `B′ = Fin d`, and states `τ_RB′` with
`supp τ ⊆ supp ω`), for every rate `r ≥ 0`,
`E_sc,eg(r, 𝒩) ≤ sup_{0<s<1} { sr − sup_{ω,τ} [−sH(R|B′)_τ − D(τ‖ω)] }`. -/
theorem lemma_16 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    ∃ Esc : ℝ, Tendsto (egExpSeq U r) atTop (𝓝 Esc) ∧
      Esc ≤ ⨆ s : Set.Ioo (0 : ℝ) 1, (s.1 * r - sSup {v : ℝ | ∃ (d : ℕ)
        (ψ : Matrix (A × A) (A × A) ℂ) (L : KrausChannel B (Fin d))
        (τ : Matrix (A × Fin d) (A × Fin d) ℂ),
          IsDensity ψ ∧ IsDensity τ ∧ supp τ ≤ supp (L.applyRight (chanRef U ψ)) ∧
          v = -s.1 * condEntropy τ - relEnt τ (L.applyRight (chanRef U ψ))}) := by sorry

end QCapStrongConverse
