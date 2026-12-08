-- Prove2me | Theorems.hex_7d.hex_f9.Thm_UnivCQCoding_proposition_S_7
-- name    : UnivCQCoding.proposition_S_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:20.0416+00:00
-- url     : https://prove2.me/theorems/7df9d119-ece5-5da3-aa00-a660fc7e19eb
-- title:
--   Proposition S.7 — minimax identity for $F_R$ with attained optima forming a saddle point (three clauses)
-- statement:
--   **Proposition S.7** (Minimax identity). For any classical-quantum channel $W:x\mapsto\rho_x$ on $\mathbb C^d$, probability distribution $P$ and target rate $R>0$:
--
--   (i) $\inf_{\sigma\in\mathrm D(H)}\sup_{0\le s\le1}F_R(s,\sigma)=\sup_{0\le s\le1}\inf_{\sigma\in\mathrm D(H)}F_R(s,\sigma)$, the quantities being allowed to diverge;
--
--   (ii) the infimum and the supremum are attained;
--
--   (iii) the optimizers form a saddle point: for every minimizer $\sigma^*$ and every maximizer $s^*$, $F_R(s,\sigma^*)\le F_R(s^*,\sigma^*)\le F_R(s^*,\sigma)$ for all $s\in[0,1]$, $\sigma\in\mathrm D(H)$.
--
--   Differences from the source:
--   - reading: "for any classical-quantum state $W:x\mapsto\rho_x$" → a classical-quantum channel $W$ with a probability distribution $P$; reason: $F_R$ depends on $(P,W)$ through $J$ (B20)
--   - reading: $R$ (free in (B28)) → $0<R$; reason: Appendix B's target rate is $R>0$ (Propositions S.5, S.6, Lemma S.8)
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.7, p. 15

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.7** (Minimax identity; arXiv:2610.01941v1, Proposition S.7, p. 15). For any
classical-quantum channel `W : x ↦ ρₓ`,
(i) `inf_{σ∈D(H)} sup_{0≤s≤1} F_R(s,σ) = sup_{0≤s≤1} inf_{σ∈D(H)} F_R(s,σ)` (B29), the
quantities being allowed to diverge (`EReal`);
(ii) the infimum and the supremum are attained;
(iii) their optimizers form a saddle point: for every minimizer `σ*` and every maximizer `s*`,
`F_R(s,σ*) ≤ F_R(s*,σ*) ≤ F_R(s*,σ)` for all `s ∈ [0,1]`, `σ ∈ D(H)` (B31).

`F_R(s,σ) = s[J_{1/(1+s)}(P,W|σ) − R]` for `s > 0`, `F_R(0,σ) = 0` (B28); `P` is a probability
distribution and `R > 0` the target rate of Appendix B. -/
theorem proposition_S_7 {X : Type*} [Fintype X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsProb P) (R : ℝ) (hR : 0 < R) :
    ((⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
        ⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σ.1) =
      ⨆ s : Set.Icc (0 : ℝ) 1, ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
        objF P W R s σ.1) ∧
    (∃ σs : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
        (⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σs.1) =
          ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
            ⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σ.1) ∧
    (∃ ss : Set.Icc (0 : ℝ) 1,
        (⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ}, objF P W R ss σ.1) =
          ⨆ s : Set.Icc (0 : ℝ) 1, ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
            objF P W R s σ.1) ∧
    (∀ σs : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ}, ∀ ss : Set.Icc (0 : ℝ) 1,
        (⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σs.1) =
            ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
              ⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σ.1 →
        (⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ}, objF P W R ss σ.1) =
            ⨆ s : Set.Icc (0 : ℝ) 1, ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
              objF P W R s σ.1 →
        ∀ s : Set.Icc (0 : ℝ) 1, ∀ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
          objF P W R s σs.1 ≤ objF P W R ss σs.1 ∧ objF P W R ss σs.1 ≤ objF P W R ss σ.1) := by sorry

end UnivCQCoding
