-- Prove2me | Theorems.hex_53.hex_57.Thm_FBConverseQC_corollary_5
-- name    : FBConverseQC.corollary_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:54.727213+00:00
-- url     : https://prove2.me/theorems/535774bd-0c81-5d07-b720-309e285bcb1e
-- title:
--   Corollary 5: $D^\Omega_\epsilon$ is invariant under a reversible $\Omega$-operation
-- statement:
--   In the setting of Proposition 4 ($\Omega$ closed under composition, $\mathcal N\in\mathrm{ops}^\Omega(A{:}B\to A'{:}B')$, states $\tau^{(0)},\tau^{(1)}$, $\epsilon\in[0,1]$), if there is also an operation $\mathcal N'\in\mathrm{ops}^\Omega(A'{:}B'\to A{:}B)$ with $\mathcal N'\mathcal N\tau^{(0)}=\tau^{(0)}$ and $\mathcal N'\mathcal N\tau^{(1)}=\tau^{(1)}$, then
--   $$\beta^\Omega_\epsilon(\mathcal N\tau^{(0)}\|\mathcal N\tau^{(1)})=\beta^\Omega_\epsilon(\tau^{(0)}\|\tau^{(1)}),$$
--   i.e. (24).
--
--   Differences from the source:
--   - reading: N′ ∈ ops^Ω(A : B → A′ : B′) (printed type) with subscript AB|A′B′ → N′ ∈ ops^Ω(A′ : B′ → A : B); reason: N′ is applied to Nτ, a state of A′B′, and returns a state of AB; the subscript AB|A′B′ fixes the direction
--   - reading: "If there is also an operation N′" (in the context of Proposition 4) → Proposition 4’s hypotheses (Ω closed under composition, N ∈ ops^Ω) are carried; reason: the corollary continues Proposition 4 and its proof uses it twice
--   - encoding: D^Ω_ϵ(Nτ0‖Nτ1) = D^Ω_ϵ(τ0‖τ1) (24) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Corollary 5, p. 4

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Corollary 5, p. 4, Eq. (24): in the setting of Proposition 4 (`Ω` closed
under composition, `N ∈ ops^Ω(A:B → A′:B′)`), if there is also an operation
`N′ ∈ ops^Ω(A′:B′ → A:B)` with `N′ N τ(0) = τ(0)` and `N′ N τ(1) = τ(1)`, then
`D^Ω_ϵ(N τ(0) ‖ N τ(1)) = D^Ω_ϵ(τ(0) ‖ τ(1))` (stated at the `β` level). -/
theorem corollary_5 {x y x' y' : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    (Ω : OpClass) (hΩ : ClosedUnderComp Ω) (N : QMap (x × y) (x' × y')) (hN : IsOp Ω N)
    (N' : QMap (x' × y') (x × y)) (hN' : IsOp Ω N')
    (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) (τ0 τ1 : Matrix (x × y) (x × y) ℂ)
    (h0 : IsState τ0) (h1 : IsState τ1) (hr0 : N' (N τ0) = τ0) (hr1 : N' (N τ1) = τ1) :
    betaOmega Ω ϵ (N τ0) (N τ1) = betaOmega Ω ϵ τ0 τ1 := by sorry

end FBConverseQC
