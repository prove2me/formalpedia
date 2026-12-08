-- Prove2me | Theorems.hex_98.hex_94.Thm_CatalyticQEC_eq_46_coherent_eacec
-- name    : CatalyticQEC.eq_46_coherent_eacec
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:47.997054+00:00
-- url     : https://prove2.me/theorems/989480f9-20d7-5a98-aa23-2898860eab24
-- title:
--   Eq. (46) (coherent EACEC code, p. 22) — ⟨N⟩ + n [q q] ≥ 2k [q → q q]
-- statement:
--   Let $\mathcal C$ be an $\mathbb F_4$-linear $[n,k]_4$ code correcting $S$. Then there are an isometry $E_A$ of Alice, from the $2k$-qubit message register (basis $|a\rangle$, $a\in(\mathbb F_4)^k$, labelled by $\gamma(a)$) and her halves of $n$ ebits into a $2k$-qubit copy register and $n$ channel qubits, and a CPTP map $D_B$ of Bob, from the channel qubits and his ebit halves into $2k$ qubits, such that for every $c\in S$ the protocol "append $|\Phi\rangle^{\otimes n}$, apply $E_A$, apply $N_{\gamma(c)}$ to the channel qubits, apply $D_B$" equals the $2k$-cobit channel $|a\rangle\mapsto|a\rangle_A|a\rangle_B$ (as a superoperator on the message).
--
--   Differences from the source:
--   - reading: resource inequality (46) (finite protocols, footnote 3, p. 9) → an exact protocol for every Pauli error N_{γ(c)}, c ∈ S: isometric encoder, CPTP decoder, output equal (as superoperators) to the target resource; reason: the paper uses resource inequalities for finite protocols that work for every error in the support S; Theorem 2.1 extends an exact protocol per Pauli error to channels supported in S
--   - reading: an [n, k]_4 code which corrects all such c / corrects the error set S → Cq : Submodule F4 (Fin n → F4) of dimension k with ClassCorrects Cq S (distinct elements of S never differ by a codeword); reason: the classical notion used in Prop. 5.1 and Sec. 5.2
--   - reading: "an [n, k, d; n] EACEC code, given by (44)" → any F4-linear [n, k]_4 code correcting S (no distance hypothesis); reason: d enters only through the error set the code corrects (Figure 9 uses H_4 correcting all c in the support)
--   - encoding: message |a⟩, a ∈ (F4)^k, a basis of 2k qubits; registers A, B → message register labelled by γ(a) ∈ (Z2)^{2k} (SympVec (Fin k)); output ordered (Bob's copy, Alice's copy); reason: Lean conventions; the cobit channel is symmetric in the two copies
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Eq. (46) (coherent EACEC code, p. 22), p. 22

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Eq. (46) (p. 22).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Eq. (46)** (p. 22): `⟨N⟩ + n [q q] ≥ 2k [q → q q]`. For every `F₄`-linear `[n, k]₄` code correcting
`S`, there are an encoding isometry `E_A` of Alice (message `|a⟩`, `a ∈ (F₄)^k`, on `2k` qubits labelled by
`γ(a)`, and her halves of `n` ebits, into a copy register and the `n` channel qubits) and a CPTP decoder
`D_B` of Bob (channel qubits and his ebit halves into `2k` qubits) implementing the `2k`-cobit channel
`|a⟩ ↦ |a⟩_A |a⟩_B` exactly after every Pauli error `N_{γ(c)}`, `c ∈ S`. -/
theorem eq_46_coherent_eacec {n k : ℕ} (Cq : Submodule F4 (Fin n → F4))
    (hk : Module.finrank F4 Cq = k) (S : Set (Fin n → F4)) (hS : ClassCorrects Cq S) :
    ∃ (EA : Matrix (SympVec (Fin k) × Bits (Fin n)) (SympVec (Fin k) × Bits (Fin n)) ℂ)
      (DB : Superop (Bits (Fin n) × Bits (Fin n)) (SympVec (Fin k))),
      IsIsometry EA ∧ IsCPTP DB ∧
      ∀ c ∈ S, ∀ ρ : Matrix (SympVec (Fin k)) (SympVec (Fin k)) ℂ,
        tensorId (SympVec (Fin k)) DB
            (conjMap (bobView (errMid (pauliN (gammaVec c)) *
              ((EA ⊗ₖ (1 : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ)) *
                appendEbits (SympVec (Fin k)) (Fin n)))) ρ) =
          conjMap (cobitIso (SympVec (Fin k))) ρ := by sorry

end CatalyticQEC
