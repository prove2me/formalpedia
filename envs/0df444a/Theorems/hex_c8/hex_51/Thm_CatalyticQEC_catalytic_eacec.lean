-- Prove2me | Theorems.hex_c8.hex_51.Thm_CatalyticQEC_catalytic_eacec
-- name    : CatalyticQEC.catalytic_eacec
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:01.583951+00:00
-- url     : https://prove2.me/theorems/c8518de1-01b3-5af3-885f-40e49d0cd697
-- title:
--   Catalytic EACEC code (Sec. 5.2, p. 24) — ⟨N⟩ + n [q q] + k [q q] ≥ 2k [c → c] + k [q q]
-- statement:
--   Let $\mathcal C$ be an $\mathbb F_4$-linear $[n,k]_4$ code correcting $S$. Then there are isometries $E_m$ ($m$ a $2k$-bit message) from Alice's halves of $n+k$ ebits into $k$ qubits she keeps and $n$ channel qubits, and an instrument $(D_{m'})_{m'}$ of Bob from the channel qubits and his $n+k$ ebit halves into $k$ qubits, such that for every $c\in S$ and all $m,m'$: after $E_m$ and the error $N_{\gamma(c)}$, outcome $m'$ leaves the (unnormalized) state $|\Phi\rangle\langle\Phi|^{\otimes k}$ between Bob's output and Alice's kept qubits if $m'=m$ and $0$ otherwise.
--
--   Differences from the source:
--   - reading: resource inequality ⟨N⟩ + n [q q] + k [q q] ≥ 2k [c → c] + k [q q] (finite protocols, footnote 3, p. 9) → an exact protocol for every Pauli error N_{γ(c)}, c ∈ S: isometric encoder, CPTP decoder, output equal (as superoperators) to the target resource; reason: the paper uses resource inequalities for finite protocols that work for every error in the support S; Theorem 2.1 extends an exact protocol per Pauli error to channels supported in S
--   - reading: an [n, k]_4 code which corrects all such c / corrects the error set S → Cq : Submodule F4 (Fin n → F4) of dimension k with ClassCorrects Cq S (distinct elements of S never differ by a codeword); reason: the classical notion used in Prop. 5.1 and Sec. 5.2
--   - reading: "2k [c → c] + k [q q]" → the 2k-bit message is identified with certainty and k ebits |Φ⟩^{⊗k} remain between Alice's kept qubits and Bob's output; reason: resource meaning of the inequality
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Catalytic EACEC code (Sec. 5.2, p. 24), p. 24

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 5.2, catalytic EACEC code (p. 24).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Catalytic EACEC code** (Sec. 5.2, p. 24): `⟨N⟩ + n [q q] + k [q q] ≥ 2k [c → c] + k [q q]`. For every
`F₄`-linear `[n, k]₄` code correcting `S`, Alice encodes any `2k`-bit message `m` by an isometry `E_m` on her
halves of `n + k` ebits (into `k` qubits she keeps and `n` channel qubits) and Bob applies an instrument
`(D_{m'})_{m'}` (channel qubits and his ebit halves into `k` qubits) such that after every Pauli error
`N_{γ(c)}`, `c ∈ S`, outcome `m' = m` occurs with certainty and leaves `k` ebits `|Φ⟩^{⊗k}` between Alice's
kept qubits and Bob's output. -/
theorem catalytic_eacec {n k : ℕ} (Cq : Submodule F4 (Fin n → F4)) (hk : Module.finrank F4 Cq = k)
    (S : Set (Fin n → F4)) (hS : ClassCorrects Cq S) :
    ∃ (E : SympVec (Fin k) → Matrix (Bits (Fin k) × Bits (Fin n)) (Bits (Fin (n + k))) ℂ)
      (D : SympVec (Fin k) → Superop (Bits (Fin n) × Bits (Fin (n + k))) (Bits (Fin k))),
      (∀ m, IsIsometry (E m)) ∧ IsInstrument D ∧
      ∀ c ∈ S, ∀ m m' : SympVec (Fin k),
        tensorId (Bits (Fin k)) (D m')
            (conjMap (bobView (errMid (pauliN (gammaVec c)) *
              ((E m) ⊗ₖ (1 : Matrix (Bits (Fin (n + k))) (Bits (Fin (n + k))) ℂ))))
              (ebitState (Fin (n + k)))) =
          if m' = m then ebitState (Fin k) else 0 := by sorry

end CatalyticQEC
