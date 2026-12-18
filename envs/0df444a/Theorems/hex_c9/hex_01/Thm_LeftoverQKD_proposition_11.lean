-- Prove2me | Theorems.hex_c9.hex_01.Thm_LeftoverQKD_proposition_11
-- name    : LeftoverQKD.proposition_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:14.508009+00:00
-- url     : https://prove2.me/theorems/c90147d8-7a98-5b99-ae37-73be6a5cd021
-- title:
--   Proposition 11 — $H^{\sqrt{\varepsilon_{\mathrm{pe}}(\nu)}}_{\min}(X|E\wedge\mathrm{pass})_{\sigma'}\ge H_*(\nu,t)$ over the [TL17] protocol interface
-- statement:
--   Over the interface of the [TL17] protocol with ideal BB84 measurements: the classical sampling model of Proposition 10 (law $P$, $m=k+n$, threshold $Q_{\mathrm{tol}}$); a CQ branch $\sigma_{XE\wedge\mathrm{pe}}$ ($X=\{0,1\}^n$) with $\operatorname{Tr}\sigma_{XE\wedge\mathrm{pe}}=\Pr[\mathrm{pe}]$ satisfying the entropic uncertainty relation [TL17, Corollary 5] with $c=\tfrac12$, i.e. $H^\varepsilon_{\min}(X|E\wedge\mathrm{pe})_\sigma+H^\varepsilon_{\max}(X|Y\wedge\mathrm{pe})_\sigma\ge n$ for $0\le\varepsilon<\sqrt{\Pr[\mathrm{pe}]}$; a classical syndrome register $C$ with $|C|\le2^{\mathrm{leak}_{\mathrm{ec}}}$ and a classical tag register $T$ with $2^t$ values; the state $\sigma'$ after error correction and verification, classical on $C,T$ with $XE$ marginal $\sigma_{XE\wedge\mathrm{pe}}$; and its accepted branch $\sigma'_{\wedge\mathrm{pass}}$ with $0\le\sigma'_{\wedge\mathrm{pass}}\le\sigma'$ and $\Pr[\mathrm{pass}]=\operatorname{Tr}\sigma'_{\wedge\mathrm{pass}}$. Then for every $\nu\in(0,\tfrac12-Q_{\mathrm{tol}})$ with $\varepsilon_{\mathrm{pe}}(\nu)<\Pr[\mathrm{pass}]$ (B7)
--   $$H^{\sqrt{\varepsilon_{\mathrm{pe}}(\nu)}}_{\min}(X|E\wedge\mathrm{pass})_{\sigma'}\ge H_*(\nu,t)=n[1-h(Q_{\mathrm{tol}}+\nu)]-\mathrm{leak}_{\mathrm{ec}}-t,$$
--   where the conditioning system of $\sigma'$ holds the adversary's system and the transcript $C,T$.
--
--   Differences from the source:
--   - reading: 'the state after error correction and verification' of the [TL17] protocol → the interface: sampling model `P`, CQ branch `σ` with $\operatorname{Tr}\sigma=\Pr[\mathrm{pe}]$, `σ'` classical on $C$, $T$ with $XE$ marginal `σ`, accepted branch `σpass` with $0\le\sigma'_{\wedge\mathrm{pass}}\le\sigma'$; reason: the paper refers to [TL17] for the protocol (p. 22) and its proof (p. 23) uses exactly these facts
--   - reading: the entropic uncertainty relation [TL17, Corollary 5] invoked in the proof → the hypothesis `EURHolds Qtol P σ`: $H^\varepsilon_{\min}(X|E\wedge\mathrm{pe})+H^\varepsilon_{\max}(X|Y\wedge\mathrm{pe})\ge n$ for $0\le\varepsilon<\sqrt{\Pr[\mathrm{pe}]}$; reason: it is a property of the physical measurement model of [TL17] ($c=\tfrac12$), which the paper does not describe; the chain rule [TL17, Eq. (19)] and the restriction lemma [TL17, Lemma 10] remain proof obligations
--   - generalization: 'a syndrome of at most $\mathrm{leak}_{\mathrm{ec}}$ bits and a tag of $t$ bits' → any classical registers $C$ with $|C|\le2^{\mathrm{leak}_{\mathrm{ec}}}$ and $T$ with $2^t$ values, jointly distributed with $XE$ in any way that keeps the $XE$ marginal; reason: the protocol's syndrome and tag are such registers, so the Lean statement specializes to the source
--   - generalization: round counts $m=k+n$ (the rates $\frac1k\sum$, $\frac1n\sum$ are undefined at $k=0$ or $n=0$) → every $k,n\in\mathbb N$, rounds `Fin (k + n)`, with Lean's $x/0=0$ at $k=0$ or $n=0$; reason: the Lean statement covers the source's case $k,n\ge1$ verbatim and adds the degenerate cases, where the same event predicate is used throughout
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Proposition 11, p. 23

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
import Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Proposition 11** (arXiv:2609.38306v1, p. 23), over the interface of the [TL17] protocol with
ideal BB84 measurements. Data: the classical sampling model `P` of Proposition 10 (rounds
`m = k + n`, threshold `Q_tol`); the CQ branch `σ_{XE∧pe}` (blocks `σ^x_E`, `X = {0,1}^n`) with
`Tr σ_{XE∧pe} = Pr[pe]`, satisfying the entropic uncertainty relation [TL17, Corollary 5] with
`c = ½` (hypothesis `EURHolds`); a classical syndrome register `C` with `|C| ≤ 2^{leak_ec}` and a
classical tag register `T` with `|T| = 2^t`; the state after error correction and verification
`σ'` with `XE` marginal `σ_{XE∧pe}`, and its accepted branch `σ'_{∧pass}` (`0 ≤ σ'_{∧pass} ≤ σ'`).
For every `ν ∈ (0, ½ − Q_tol)` with `ε_pe(ν) < Pr[pass] = Tr σ'_{∧pass}`:
`H^{√ε_pe(ν)}_min(X|E ∧ pass)_{σ'} ≥ H_*(ν, t) = n[1 − h(Q_tol + ν)] − leak_ec − t` (B7), where the
conditioning system `E` of `σ'` holds the adversary's system and the transcript `C, T`. -/
theorem proposition_11 (k n t : ℕ) (Qtol leak : ℝ) {E C : Type} [Fintype E] [DecidableEq E]
    [Fintype C] [DecidableEq C]
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)))
    (σ : (Fin n → Bool) → Matrix E E ℂ) (hσ : ∀ x, (σ x).PosSemidef)
    (hσtr : (cqOp σ).trace.re = (peProb Qtol P).toReal) (hEUR : EURHolds Qtol P σ)
    (hC : (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ leak)
    (σ' : (Fin n → Bool) → C → Fin (2 ^ t) → Matrix E E ℂ)
    (σpass : (Fin n → Bool) → Matrix (E × C × Fin (2 ^ t)) (E × C × Fin (2 ^ t)) ℂ)
    (hEC : IsECVerification σ σ' σpass) (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1 / 2 - Qtol)
    (hpass : (epsPe k n Qtol ν).toReal < (cqOp σpass).trace.re) :
    ((hStar n Qtol leak ν t : ℝ) : EReal) ≤
      smoothHmin (Real.sqrt (epsPe k n Qtol ν).toReal) (cqOp σpass) := by sorry

end LeftoverQKD
