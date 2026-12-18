-- Prove2me | Theorems.hex_ca.hex_f3.Thm_RealQT_theorem_C_1
-- name    : RealQT.theorem_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:02.587489+00:00
-- url     : https://prove2.me/theorems/caf3df26-2555-5817-9164-155a2e7e232b
-- title:
--   Theorem C.1 — locality-preserving RQT reproduction of adaptive QT statistics
-- statement:
--   There are fixed maps — $\Phi_0$ from QT states to RQT states, $\Phi_{\mathcal E}$ from QT block channels to RQT block channels and $\Phi_{\mathcal M}$ from QT block measurement subchannels to RQT block subchannels — each seeing only its own QT component and the block of subsystems it acts on, such that:
--
--   1. $\Phi_0$ sends every QT state of $n\ge1$ subsystems with spaces $\mathbb C^{d_i}$ to an RQT state on $\bigotimes_i\mathbb R^{2d_i}$;
--   2. $\Phi_{\mathcal E}$ sends every CPTP channel on a block of subsystems (possibly changing their dimensions) to a real CPTP channel on the corresponding real block;
--   3. $\Phi_{\mathcal M}$ sends every block instrument $\{Y\mapsto N_xYN_x^\dagger\}_x$, $\sum_xN_x^\dagger N_x=\mathbb 1$, to a real instrument;
--   4. for every finite adaptive $n$-partite QT protocol — any initial state $\rho^{(0)}$, then rounds of block-factorised channels over history-dependent partitions $\lambda_t$ followed by block-factorised measurements over history-dependent partitions $\mu_t$ — the RQT protocol built from $\Phi_0(\rho^{(0)})$ and the images of all block channels and block subchannels, recombined by $\otimes_K$ over the same partitions, gives every outcome string the same probability:
--   $$
--   p_{\mathbb R}(x_{\le t})=p(x_{\le t})\qquad\text{for every }0\le t\le T\text{ and every }x_{\le t}.
--   $$
--
--   Consequently $p(x_t\mid x_{<t})=p_{\mathbb R}(x_t\mid x_{<t})$ whenever $p(x_{<t})>0$ (eq. (90)) and $p(x_{\le T})=p_{\mathbb R}(x_{\le T})$ (eq. (91)). The real protocol has the same locality labels (clause 1), the same statistics (clause 2), and is built componentwise and context-independently (clause 3): no real operation depends on the initial state or on any other operation of the protocol.
--
--   **Formalization Note** The maps are quantified before the protocols ($\exists\,\Phi_0,\Phi_{\mathcal E},\Phi_{\mathcal M}\ \forall$ protocols), which is clause 3; the real protocol is computed from them over the same partitions, which is clause 1.
--
--   Differences from the source:
--   - reading: clause 3: each RQT operation depends only on its QT counterpart → maps $\Phi_0$, $\Phi_{\mathcal E}$, $\Phi_{\mathcal M}$ fixed before every protocol; $\Phi_{\mathcal E}$, $\Phi_{\mathcal M}$ receive only the block (its subsystems and spaces) and the QT block channel, resp. the subchannel $Y\mapsto NYN^\dagger$ as a map; reason: the quantifier order $\exists$ maps $\forall$ protocols is the componentwise, context-independent construction
--   - reading: a measurement whose Kraus operators factorise over the blocks of $P(\mu_t)$, $x_t=(x_{t,1},\dots,x_{t,q})$ → one complete Kraus family (an instrument) per block, block $\beta$'s operator depending on $x_{t,\beta}$; reason: Fig. 5 and eq. (94) (one instrument per block); a globally complete factorised family can be rescaled blockwise to this form without changing its subchannels
--   - reading: (90) for every round and history; (91) for full strings → equality of the joint probabilities of every outcome prefix $x_{\le t}$, $0\le t\le T$; reason: implies (90) wherever $p(x_{<t})>0$ (where (90) is defined) and (91)
--   - generalization: RQT counterpart on unspecified real Hilbert spaces $\tilde{\mathcal H}$ → real subsystem spaces of dimension $2d_i$, with $\Phi_0$ a single map for all $n$ and all dimensions; reason: implies the existential statement
--   - encoding: adaptive process with history-dependent operations, labels and dimensions → a finite tree of rounds (continuation per outcome); partitions as onto labellings; CPTP and instruments in Kraus form; $n\ge1$; reason: the source's protocols are exactly these trees
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 51 (PDF p. 51), Theorem C.1, eqs. (90)–(91), pp. 51–52

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_b3.hex_6e.Def_RealQT_AdaptiveProtocol

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Theorem C.1** (locality-preserving RQT reproduction of adaptive QT statistics, eqs. (90)–(91),
p. 51). There are fixed maps — `Φ₀` from QT states to RQT states, `Φ_E` from QT block channels to
RQT block channels and `Φ_M` from QT block measurement subchannels to RQT block subchannels — each
seeing only its own QT component (and the block it acts on), such that:
`Φ₀` sends every QT state of `n ≥ 1` subsystems to an RQT state; `Φ_E` sends every CPTP block channel
to a real CPTP block channel; `Φ_M` sends every block instrument `{Y ↦ N_x Y N_x†}_x` to a real
instrument; and for every finite adaptive `n`-partite QT protocol and initial state `ρ⁽⁰⁾`, the RQT
protocol built from `Φ₀(ρ⁽⁰⁾)` and the images of all block channels and subchannels, recombined with
`⊗_K` over the same partitions `λₜ`, `µₜ`, gives every outcome string `x_{≤t}` (`0 ≤ t ≤ T`) the same
probability: `p_ℝ(x_{≤t}) = p(x_{≤t})`. Hence the conditional probabilities agree,
`p(xₜ | x_{<t}) = p_ℝ(xₜ | x_{<t})` (90), and so do the full-string probabilities (91). -/
theorem theorem_C_1 :
    ∃ (Φ₀ : (n : ℕ) → (κ : Fin n → Type) → Matrix (∀ i, κ i) (∀ i, κ i) ℂ →
        Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (ΦE : ChannelMapFamily) (ΦM : SubchannelMapFamily),
      (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
          (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ), 1 ≤ n → IsDensity ρ → IsDensity (Φ₀ n κ ρ)) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] (κin κout : F → Type)
          [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
          [∀ i, Fintype (κout i)] [∀ i, DecidableEq (κout i)]
          (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ),
        IsCPTP E → IsCPTP (ΦE F κin κout E)) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] (κ : F → Type)
          [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : Type) [Fintype X]
          (N : X → Matrix (∀ i, κ i) (∀ i, κ i) ℂ),
        ∑ x, (N x)ᴴ * N x = 1 →
        IsInstrument (fun x => ΦM F κ (fun Y => N x * Y * (N x)ᴴ))) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (S : Spaces n) (T : ℕ) (P : AdaptiveProtocol n S T), P.IsQT →
        ∀ ρ₀ : Matrix (∀ i, S.sp i) (∀ i, S.sp i) ℂ, IsDensity ρ₀ →
          ∀ r : P.Prefix, P.rqtProb ΦE ΦM (Φ₀ n S.sp ρ₀) r = P.qtProb ρ₀ r := by sorry

end RealQT
