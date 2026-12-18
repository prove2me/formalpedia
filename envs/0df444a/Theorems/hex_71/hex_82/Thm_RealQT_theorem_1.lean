-- Prove2me | Theorems.hex_71.hex_82.Thm_RealQT_theorem_1
-- name    : RealQT.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:51.446128+00:00
-- url     : https://prove2.me/theorems/7182c412-713d-5fa8-993b-416d36254fe4
-- title:
--   Theorem 1 — finite-network QT correlations with operationally independent sources have RQT models
-- statement:
--   Consider a finite network: $n\ge1$ subsystems with complex spaces $\mathbb C^{d_i}$, a partition $\mathcal S$ of the subsystems into sources, a partition of the subsystems into $m$ parties (each measures one block), a QT state $\rho$ that is operationally independent with respect to $\mathcal S$, and for each party $t$ a family of POVMs $\{F^t_{a|x}\}_a$ indexed by settings $x\in X_t$ with finitely many outcomes. Then there exist an RQT state $\rho_{\mathbb R}$ on $\bigotimes_i\mathbb R^{2d_i}$, operationally independent with respect to $\mathcal S$, and real POVMs $\{R^t_{a|x}\}_a$ on the same parties with the same settings and outcomes, such that for all settings and outcomes
--
--   $$
--   \operatorname{Re}\operatorname{tr}\big[\rho\,(F^1_{a_1|x_1}\otimes_K\cdots\otimes_KF^m_{a_m|x_m})\big]=\operatorname{tr}\big[\rho_{\mathbb R}\,(R^1_{a_1|x_1}\otimes_K\cdots\otimes_KR^m_{a_m|x_m})\big].
--   $$
--
--   If independent sources need only be operationally independent, RQT reproduces every QT network correlation.
--
--   Differences from the source:
--   - reading: 'any finite network of independent sources and locally measuring parties … an equivalent RQT model' → subsystems with a source partition and a measurement partition; an RQT state operationally independent w.r.t. the same sources and real POVMs on the same parties with the same settings and outcomes; reason: the network model of Section 3 (pp. 10–18) and Proposition 8
--   - generalization: some RQT model → an RQT model on real subsystems of dimension $2d_i$; reason: the dimension of the construction; implies the existential statement
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 5 (PDF p. 5), Theorem 1

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Theorem 1** (p. 5). For any finite network of independent sources and locally measuring
parties, if the sources are required only to be operationally independent, every outcome
distribution predicted by the QT model of the network is also predicted by an equivalent RQT
model. Here: `n ≥ 1` subsystems with spaces `ℂ^{dᵢ}`, a source partition `S` into `p` blocks, a
measurement partition into `m` blocks (one party per block), a QT state `ρ` operationally independent
w.r.t. `S`, and for each party `t` POVMs `{F^t_{a|x}}_a` indexed by settings `x ∈ X_t` with finite
outcome sets. Then there are an RQT state `ρ_ℝ` on `⊗ᵢ ℝ^{2dᵢ}`, operationally independent w.r.t. `S`,
and real POVMs `{R^t_{a|x}}_a` on the same parties with the same settings and outcomes, such that for
all settings and outcomes `Re tr[ρ (⊗_{K,t} F^t_{a_t|x_t})] = tr[ρ_ℝ (⊗_{K,t} R^t_{a_t|x_t})]`. -/
theorem theorem_1 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρ : IsDensity ρ) (hind : IsOpIndep bS ρ)
    (X α : Fin m → Type) [∀ t, Fintype (α t)]
    (F : ∀ t, X t → α t → Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ)
    (hF : ∀ t x, IsPOVM (F t x)) :
    ∃ (ρR : Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (R : ∀ t, X t → α t →
        Matrix (BlockSpace (fun i => Fin 2 × κ i) bM t) (BlockSpace (fun i => Fin 2 × κ i) bM t) ℝ),
      IsDensity ρR ∧ IsOpIndep bS ρR ∧ (∀ t x, IsPOVM (R t x)) ∧
      ∀ (x : ∀ t, X t) (a : ∀ t, α t),
        (ρ * blockKron bM (fun t => F t (x t) (a t))).trace.re =
          (ρR * blockKron bM (fun t => R t (x t) (a t))).trace := by sorry

end RealQT
