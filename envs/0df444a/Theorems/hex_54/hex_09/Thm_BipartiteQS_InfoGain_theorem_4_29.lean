-- Prove2me | Theorems.hex_54.hex_09.Thm_BipartiteQS_InfoGain_theorem_4_29
-- name    : BipartiteQS.InfoGain.theorem_4_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:27:14.769784+00:00
-- url     : https://prove2.me/theorems/5409e919-67b3-501f-956c-b11fb1924910
-- title:
--   Theorem 4.29 — cheat sensitivity of CS-Bob-LOCKCOM against Bob: χ(E^C) ≤ 4√ε log d + 2μ(2√ε) (corrected: ε ≤ 1/4 or bound ≥ log d − h(½ + 1/(2√d)))
-- statement:
--   Consider the protocol CS-Bob-LOCKCOM$(\log d,\{\mathbb 1,U\})$ with $U$ a Fourier transform of a finite abelian group $G$, $d=|G|$ (the quantum Fourier transform, or $H^{\otimes n}$ for $d=2^n$), honest Alice and a cheating Bob: Alice prepares $|\psi\rangle=\tfrac1{\sqrt{2d}}\sum_{x,r}|x\rangle_X|r\rangle_R|r\rangle_{R'}U_r|x\rangle_Y$ ($U_0=\mathbb 1$, $U_1=U$) and sends $Y$; Bob applies any isometry $V_{cheat}:Y\to CQ$, receives $R'$, applies any isometry $V_{prepare}:R'Q\to R'ST$ and returns $S$; Alice measures $S$ in the computational basis and detects cheating when the outcome differs from $x$, which happens with probability $\tfrac1d\sum_x(1-\operatorname{Tr}|x\rangle\langle x|\rho^S_x)$, $\rho^S_x$ the state of $S$ given $X=x$. If Bob is detected cheating with probability less than $\epsilon$, where either $\epsilon\le\tfrac14$ or $\log d-h(\tfrac12+\tfrac1{2\sqrt d})\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon)$ ($h$ the binary entropy), then his classical information gain obeys
--   $$\chi(E^C)\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon),$$
--   where $E^C=\{\tfrac1d,\rho^C_x\}$, $\rho^C_x=\tfrac12(\rho^C_{x0}+\rho^C_{x1})$, $\rho^C_{xr}$ the state of $C$ given $X=x$, $R=r$ (4.11), $\mu(x)=\min\{-x\log x,\tfrac1e\}$ and logarithms are to base 2.
--
--   Differences from the source:
--   - correction: ε unrestricted (any disturbance ε) → hypothesis ε ≤ 1/4 ∨ log d − h(½ + 1/(2√d)) ≤ 4√ε log d + 2μ(2√ε) (h = binEntropy2, bits); reason: for ε > 1/4 the argument x = 2√ε of μ exceeds 1, μ(x) < 0 and the bound equals 2x log(d/x); every strategy has χ(E^C) ≤ χ({1/d, ½(|x⟩⟨x| + U|x⟩⟨x|U†)}) = log d − h(½ + 1/(2√d)) by data processing (|⟨x|U|x⟩| = 1/√d), so the claim holds whenever the bound is at least this value, and for 1/4 < ε ≤ 1 − 1/d the bound 2x log(d/x) (x = 2√ε ∈ (1, 2)) is at least log d (concave in x, checked at both ends); otherwise ε > 1 − 1/d and the claim fails: d = 1 (χ = 0, P_det = 0, bound negative), and for d ≥ 2 V_cheat = 𝟙 into C (Q trivial) with V_prepare sending S = |0⟩ has P_det = 1 − 1/d < ε and attains χ(E^C) = log d − h(½ + 1/(2√d)) (d = 2, ε = 1: ≈ 0.40 > 4 + 2μ(2) = 0); for ε ≤ 1/4 the printed proof goes through with Lemma 4.26 as corrected; excluded cases: exactly the failing ones
--   - generalization: LOCKCOM(log d, {𝟙, U}) with U the quantum Fourier transform or, for d = 2^n, the Hadamard transform H^⊗n (p. 156) → IsFourierTransform U for any finite abelian group G, |G| = d (columns may be relabelled); reason: the QFT is the Fourier transform of Z_d and H^⊗n that of Z_2^n; relabelling the columns only renames the strings x in the r = 1 branch and changes neither P_det's bound nor χ(E^C)'s, and the proof uses only Lemma 4.22, which holds for every finite abelian group
--   - generalization: Bob's C is a classical register and Q contains a copy of C (assumed on p. 156 as no loss of generality), so V_prepare acts on R′Q only → any isometry V_cheat : Y → CQ with C an arbitrary finite quantum register and no copy assumption; V_prepare acts on R′Q; reason: steps (4.12)–(4.19) of the proof never use the copy or the classicality of C; strategies with a classical C copied into Q are among the isometries allowed, so the statement specializes to the thesis's
--   - encoding: unitaries V_cheat : Y → CQ and V_prepare : R′Q → R′ST (p. 156–157) → isometries V : ℂ^G → ℂ^{C×Q} and W : ℂ^{2×Q} → ℂ^{2×(G×T)} (V†V = 𝟙, W†W = 𝟙), C, Q, T arbitrary finite types; reason: in the communication model of p. 154 Bob's ancillas start in |0⟩, so a unitary splitting Y is an isometry, and every isometry arises so; same instances
--   - reading: ρ^S_x := Tr_{XRR′T}|x⟩⟨x||ψ⟩⟨ψ|^{XRR′ST} (printed without normalisation; C not shown) → ρ^S_x = d · Tr_{XRR′CT}[(|x⟩⟨x|_X ⊗ 𝟙)|ψ⟩⟨ψ|], the normalised state of S given X = x; reason: unnormalised, Tr ρ^S_x = 1/d and the printed detection probability would be ≥ 1 − 1/d for every strategy, honest Bob included; the ρ^Z_{xr} defined on the same page carry the normalisation 1/(p_x p_r), and Alice's comparison of S with X is the probability Σ_x (1/d)(1 − ⟨x|ρ^S_x|x⟩); C belongs to Bob's laboratory and is traced out with T
--   - encoding: detected with probability less than ε; χ(E^C) of (4.11); logarithms to base 2 (p. xviii); μ(x) = min{−x log x, 1/e} as printed → detectionProb U V W < ε (strict); chiEC U V = holevoChi with p_x = 1/d and ρ^C_x = ½(ρ^C_{x0} + ρ^C_{x1}); Real.logb 2; fannesMu; d = Fintype.card G; reason: Lean convention; same values
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 4.29, p. 157

import Mathlib
import Definitions.hex_6e.hex_57.Def_BipartiteQS_InfoGain_Basic
import Definitions.hex_7e.hex_86.Def_BipartiteQS_InfoGain_Lockcom

namespace BipartiteQS.InfoGain

open QAlgorithms

/-- Theorem 4.29 (cheat sensitivity of CS-Bob-LOCKCOM(log d, {𝟙, U}) against Bob), Christandl
2006, arXiv:quant-ph/0604183v1, p. 157 (corrected: `ε ≤ 1/4` or the bound at
least `log d − h(½ + 1/(2√d))`). `U` is a Fourier transform of the
finite abelian group `G`, `d = |G|`. Honest Alice commits `|ψ⟩ = (2d)^{-1/2} Σ_{x,r}
|x⟩|r⟩|r⟩U_r|x⟩`; Bob applies any isometry `V_cheat : Y → CQ` and, after receiving `R′`, any
isometry `V_prepare : R′Q → R′ST`, and returns `S`. If Alice detects Bob cheating with probability
less than `ε` (and `ε ≤ 1/4` or `log d − h(½ + 1/(2√d)) ≤ 4√ε log d + 2μ(2√ε)`), then Bob's classical information gain obeys
`χ(E^C) ≤ 4√ε log d + 2μ(2√ε)`. -/
theorem theorem_4_29 {G C Q T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q] [Fintype T] [DecidableEq T]
    (U : Matrix G G ℂ) (hU : IsFourierTransform U)
    (V : Matrix (C × Q) G ℂ) (hV : V.conjTranspose * V = 1)
    (W : Matrix (Fin 2 × (G × T)) (Fin 2 × Q) ℂ) (hW : W.conjTranspose * W = 1)
    (ε : ℝ) (hε : ε ≤ 1 / 4 ∨
      Real.logb 2 (Fintype.card G : ℝ) -
          binEntropy2 (1 / 2 + 1 / (2 * Real.sqrt (Fintype.card G : ℝ))) ≤
        4 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε))
    (hdet : detectionProb U V W < ε) :
    chiEC U V ≤
      4 * Real.sqrt ε * Real.logb 2 (Fintype.card G : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε) := by sorry

end BipartiteQS.InfoGain
