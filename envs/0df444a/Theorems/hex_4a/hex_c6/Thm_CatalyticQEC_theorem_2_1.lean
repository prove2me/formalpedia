-- Prove2me | Theorems.hex_4a.hex_c6.Thm_CatalyticQEC_theorem_2_1
-- name    : CatalyticQEC.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:01.910277+00:00
-- url     : https://prove2.me/theorems/4ac6f065-485f-5cf1-b725-bb38062fbed0
-- title:
--   Theorem 2.1 — correcting every Pauli error of supp(N) corrects the channel N
-- statement:
--   Let $N(\rho)=\sum_iA_i\rho A_i^\dagger$ ($\sum_iA_i^\dagger A_i=1$) be a Kraus representation of a channel on Alice's $n$ qubits, $A_i=\sum_u\alpha_{i,u}N_u$ its Pauli expansion and $\mathrm{supp}(N)=\{u:\exists i,\ \alpha_{i,u}\neq0\}$. Let $U_{\mathrm{enc}}$ be an isometry from a message space $K$ into Alice's $n$ qubits and an untouched register $R$ (Bob's ebit halves, $U_{\mathrm{app}}$ absorbed into $U_{\mathrm{enc}}$), and $D$ a CPTP decoder. If $D\circ(\hat N_u\otimes\mathrm{id}_R)\circ\hat U_{\mathrm{enc}}=\mathrm{id}$ for every $u\in\mathrm{supp}(N)$, then $D\circ(N\otimes\mathrm{id}_R)\circ\hat U_{\mathrm{enc}}=\mathrm{id}$.
--
--   Differences from the source:
--   - generalization: message space k qubits, Û_enc after absorbing U_app (target n qubits and Bob's c ebit halves) → any finite message space K and any finite untouched register R; reason: K = k qubits and R = Bob's c qubits is the paper's case
--   - reading: supp(N) "(non-uniquely)" defined from a Kraus representation → for every Kraus family A of N, supp = {u : ∃ i, 2^{−n} Tr(N_u† A_i) ≠ 0}; reason: the Pauli coefficients are unique given A_i; the theorem holds for each representation
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Theorem 2.1, p. 11

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Theorem 2.1 (p. 11).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Theorem 2.1** (p. 11). Let `N(ρ) = Σ_i A_i ρ A_i†` be a Kraus representation of a channel on Alice's `n`
qubits and `supp(N) = {u : ∃ i, α_{i,u} ≠ 0}`, `A_i = Σ_u α_{i,u} N_u`. If `D ∘ N̂_u ∘ Û_enc = id` for every
`u ∈ supp(N)`, then `D ∘ N ∘ Û_enc = id`. Here `U_enc` maps the message into Alice's `n` qubits and an untouched
register `R` (Bob's ebit halves after absorbing `U_app`), and `N`, `N̂_u` act on Alice's qubits. -/
theorem theorem_2_1 {n r : ℕ} {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    (Uenc : Matrix (Bits (Fin n) × R) K ℂ) (hU : IsIsometry Uenc)
    (D : Superop (Bits (Fin n) × R) K) (hD : IsCPTP D)
    (A : Fin r → Op (Fin n)) (hA : IsKrausTP A)
    (h : ∀ u ∈ krausSupport A, CorrectsPauliError Uenc D u) :
    ∀ ρ : Matrix K K ℂ, D (tensorId R (krausMap A) (conjMap Uenc ρ)) = ρ := by sorry

end CatalyticQEC
