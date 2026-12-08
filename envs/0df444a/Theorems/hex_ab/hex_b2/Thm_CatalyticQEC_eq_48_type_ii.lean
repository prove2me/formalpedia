-- Prove2me | Theorems.hex_ab.hex_b2.Thm_CatalyticQEC_eq_48_type_ii
-- name    : CatalyticQEC.eq_48_type_ii
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:09.203177+00:00
-- url     : https://prove2.me/theorems/abb2804d-f705-5384-942b-87675e4dee34
-- title:
--   Eq. (48) (type II EAQEC code, p. 23) — ⟨N⟩ + (n + k) [q q] ≥ k [q → q] + 2k [q q], a type II [[n, k; n − k; 2k]] code
-- statement:
--   Let $\mathcal C$ be an $\mathbb F_4$-linear $[n,k]_4$ code correcting $S\subseteq(\mathbb F_4)^n$. Then there are an isometry $E_A$ of Alice, from $k$ message qubits and her halves of $n+k$ ebits into $2k$ qubits she keeps and $n$ channel qubits, and a CPTP map $D_B$ of Bob, from the channel qubits and his $n+k$ ebit halves into $k$ message qubits and $2k$ further qubits, such that for every $c\in S$ the protocol "append $|\Phi\rangle^{\otimes(n+k)}$, apply $E_A$, apply $N_{\gamma(c)}$ to the channel qubits, apply $D_B$" maps every message state $\rho$ to $\rho$ (at Bob) $\otimes\,|\Phi\rangle\langle\Phi|^{\otimes2k}$ (Alice's kept qubit $j$ with Bob's qubit $j$): a type II $[[n,k;n-k;2k]]$ EAQEC code.
--
--   Differences from the source:
--   - reading: resource inequality (48) (finite protocols, footnote 3, p. 9) → an exact protocol for every Pauli error N_{γ(c)}, c ∈ S: isometric encoder, CPTP decoder, output equal (as superoperators) to the target resource; reason: the paper uses resource inequalities for finite protocols that work for every error in the support S; Theorem 2.1 extends an exact protocol per Pauli error to channels supported in S
--   - reading: an [n, k]_4 code which corrects all such c / corrects the error set S → Cq : Submodule F4 (Fin n → F4) of dimension k with ClassCorrects Cq S (distinct elements of S never differ by a codeword); reason: the classical notion used in Prop. 5.1 and Sec. 5.2
--   - encoding: registers of Alice and Bob in Figures 9-10 → message Fin k, ebit registers Fin (n + k), Alice's kept and Bob's extra qubits Fin (2k); Bob's output ordered ((message, extra), Alice's kept); reason: Lean convention for the register layout
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Eq. (48) (type II EAQEC code, p. 23), p. 23

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Eq. (48) (p. 23).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Eq. (48), type II `[[n, k; n - k; 2k]]` EAQEC code** (p. 23): `⟨N⟩ + (n + k) [q q] ≥ k [q → q] + 2k [q q]`.
For every `F₄`-linear `[n, k]₄` code correcting `S`, there are an encoding isometry `E_A` of Alice (`k`
message qubits and her halves of `n + k` ebits into `2k` qubits she keeps and `n` channel qubits) and a
CPTP decoder `D_B` of Bob (channel qubits and his ebit halves into `k` message qubits and `2k` qubits) such
that after every Pauli error `N_{γ(c)}`, `c ∈ S`, the message arrives at Bob and Alice's kept qubits share
`2k` ebits `|Φ⟩^{⊗2k}` with Bob's `2k` qubits (Alice's `j` with Bob's `j`). -/
theorem eq_48_type_ii {n k : ℕ} (Cq : Submodule F4 (Fin n → F4)) (hk : Module.finrank F4 Cq = k)
    (S : Set (Fin n → F4)) (hS : ClassCorrects Cq S) :
    ∃ (EA : Matrix (Bits (Fin (2 * k)) × Bits (Fin n)) (Bits (Fin k) × Bits (Fin (n + k))) ℂ)
      (DB : Superop (Bits (Fin n) × Bits (Fin (n + k))) (Bits (Fin k) × Bits (Fin (2 * k)))),
      IsIsometry EA ∧ IsCPTP DB ∧
      ∀ c ∈ S, ∀ ρ : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ,
        tensorId (Bits (Fin (2 * k))) DB
            (conjMap (bobView (errMid (pauliN (gammaVec c)) *
              ((EA ⊗ₖ (1 : Matrix (Bits (Fin (n + k))) (Bits (Fin (n + k))) ℂ)) *
                appendEbits (Bits (Fin k)) (Fin (n + k))))) ρ) =
          conjMap (appendEbits (Bits (Fin k)) (Fin (2 * k))) ρ := by sorry

end CatalyticQEC
