-- Prove2me | Theorems.hex_50.hex_6a.Thm_CatalyticQEC_seed_qec
-- name    : CatalyticQEC.seed_qec
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:35.039505+00:00
-- url     : https://prove2.me/theorems/506a2815-6fad-52a3-86de-ffb8b973e01d
-- title:
--   Seed QEC construction (Sec. 4, pp. 20-21) (corrected: Υ also maps g_{c+1..n′} onto C′^⊥; CQEC encoder type) — CQEC + seed QEC gives a dual-containing QEC code
-- statement:
--   (i) For channels $N$, $N'$ on $n$, $n'$ qubits (Kraus families), an $[[n,k;c]]$ CQEC code $(E,D)$ for $N$ and an $[[n',c;0]]$ QEC code $(E',D')$ for $N'$ ($D'\circ N'\circ\hat E'=\mathrm{id}^{\otimes c}$) give an $[[n+n',k;0]]$ QEC code $(E'',D'')$ for $N\otimes N'$. (ii) Let $C\le(\mathbb Z_2)^{2n}$ with a Theorem 2.4 basis and parity check matrix $H$; $C'\le(\mathbb Z_2)^{2n'}$, $n'=c+m'$, the code of an $[[n',c;0]]$ QEC code, with $H'$ (rows $h'_1..h'_{m'}$ a basis of $C'^\perp$); $u_1,\dots,u_c$ such that $\mathrm{span}\{u_i\}+C'^\perp$ is isotropic of dimension $n'$; and $\Upsilon$ a symplectomorphism of $(\mathbb Z_2)^{2n'}$ with $\Upsilon(g_i)=u_i$ ($i\le c$) that maps $g_{c+1},\dots,g_{n'}$ onto a basis of $C'^\perp$. Then the rows of $B'=\Upsilon(B)$ ($B$'s columns on the first $c$ qubits) lie in $C'$, and the $n+n'-k$ rows of $\tilde H_{\mathrm{aug}}=\begin{pmatrix}H&B'\\0&H'\end{pmatrix}$ are linearly independent and pairwise orthogonal, i.e. $\tilde H_{\mathrm{aug}}$ is the parity check matrix of a dual-containing $[[n+n',k;0]]$ code.
--
--   Differences from the source:
--   - correction: "Let Υ be a symplectomorphism such that Υ(g_i) = u_i. … Note that the rows of B′ are in C′." → additional hypothesis: Υ maps g_{c+1}, …, g_{n′} onto a basis of C′^⊥ (such Υ exists by Theorem 1.1); reason: counterexample to the printed claim: n′ = 2, c = 1, C′^⊥ = span{Z_2}, u_1 = Z_1, Υ: g_1↦Z_1, h_1↦X_1+X_2, g_2↦Z_1+Z_2, h_2↦X_2 is a symplectomorphism with Υ(g_1) = u_1, but the row Υ(h_1) = X_1+X_2 of B′ anticommutes with Z_2, so it is not in C′; with the hypothesis, Υ(h_i) ⊙ Υ(g_{c+j}) = 0 puts every row in C′
--   - correction: CQEC encoder E : L^{⊗k} ⊗ L^{⊗c} → L^{⊗n} (p. 19) → E : k qubits → n channel qubits ⊗ c catalyst qubits (IsCQECCode); reason: typo copied from the EAQEC definition: (39) composes E with N ⊗ id^{⊗c} on n + c qubits and returns k qubits, and Figure 5 feeds k − c data and c catalyst qubits in and n + c out
--   - reading: "[n, k; c] CQEC code", "[n′, c; 0] QEC code", "is the parity check matrix for the combined [n + n′, k; 0] QEC code … must be dual-containing" → [[n, k; c]] and [[n′, c; 0]] codes; the n + n′ − k rows of H̃_aug are independent and pairwise orthogonal; reason: double-bracket codes of Sec. 2; a dual-containing [[N, k; 0]] code is one whose parity-check rowspace is isotropic of dimension N − k
--   - encoding: C′ ⊂ (Z2)^{2n′}, B′ an (n − k + c) × 2n′ matrix, combined vectors in (Z2)^{2(n+n′)} → n′ = c + m′, B's columns on the first c qubits (padFirst), combined vectors as pairs, channels as Kraus families; reason: Lean conventions; same objects
-- source:
--   arXiv:quant-ph/0608027v2, Seed QEC construction (Sec. 4, pp. 20-21), p. 20

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 4, seed QEC construction (pp. 20-21).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Seed QEC construction** (Sec. 4, pp. 20-21), corrected. (i) An `[[n, k; c]]` CQEC code for `N` and an
`[[n', c; 0]]` QEC code for `N'` give an `[[n + n', k; 0]]` QEC code for `N ⊗ N'`. (ii) Let `H` be the
parity check matrix of the `[[n, k; c]]` code `C` (rows a Theorem 2.4 basis of `C^⊥`), `C'` the
`[[n', c; 0]]` code (`n' = c + m'`, `C'^⊥` isotropic) with `H'` (rows `h'`, a basis of `C'^⊥`), `u_1..u_c`
completing `C'^⊥` to a maximal (`n'`-dimensional) isotropic subspace, and `Υ` a symplectomorphism with
`Υ(g_i) = u_i` (`i < c`) **that also maps `g_c, …, g_{n'-1}` onto a basis of `C'^⊥`**. Then the rows of
`B' = Υ(B)` (Bob's columns of `B` read as the first `c` qubits of `(Z₂)^{2n'}`) lie in `C'`, and the
`n + n' - k` rows of `H̃_aug = (H, B'; 0, H')` are linearly independent and pairwise orthogonal, i.e.
`H̃_aug` is the parity check matrix of a dual-containing `[[n + n', k; 0]]` code. -/
theorem seed_qec :
    (∀ {n n' k c r r' : ℕ} (K : Fin r → Op (Fin n)) (K' : Fin r' → Op (Fin n')),
      IsKrausTP K → IsKrausTP K' →
      ∀ (E : Matrix (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)) ℂ)
        (D : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k))), IsCQECCode (krausMap K) E D →
      ∀ (E' : Matrix (Bits (Fin n')) (Bits (Fin c)) ℂ) (D' : Superop (Bits (Fin n')) (Bits (Fin c))),
        IsIsometry E' → IsCPTP D' → (∀ ρ, D' (krausMap K' (conjMap E' ρ)) = ρ) →
      ∃ (E'' : Matrix (Bits (Fin n) × Bits (Fin n')) (Bits (Fin k)) ℂ)
        (D'' : Superop (Bits (Fin n) × Bits (Fin n')) (Bits (Fin k))),
        IsIsometry E'' ∧ IsCPTP D'' ∧ ∀ ρ, D'' (krausMap (krausTensor K K') (conjMap E'' ρ)) = ρ) ∧
    (∀ {n k ℓ c m' : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n)))
      (u v : CanonReg k ℓ c → SympVec (Fin n)), IsParityCheckBasis C u v →
      ∀ (C' : Submodule (ZMod 2) (SympVec (Fin (c + m')))), IsCodeParams (c + m') c 0 C' →
      ∀ h' : Fin m' → SympVec (Fin (c + m')), LinearIndependent (ZMod 2) h' →
        Submodule.span (ZMod 2) (Set.range h') = perp C' →
      ∀ uc : Fin c → SympVec (Fin (c + m')),
        IsIsotropic (Submodule.span (ZMod 2) (Set.range uc) ⊔ perp C') →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range uc) ⊔ perp C' :
          Submodule (ZMod 2) (SympVec (Fin (c + m')))) = c + m' →
      ∀ Υ : SympVec (Fin (c + m')) ≃ₗ[ZMod 2] SympVec (Fin (c + m')), IsSymplectomorphism Υ →
        (∀ i : Fin c, Υ (stdG (Fin.castAdd m' i)) = uc i) →
        Submodule.span (ZMod 2) (Set.range (fun j : Fin m' => Υ (stdG (Fin.natAdd c j)))) = perp C' →
      (∀ r : RowIdx ℓ c, Υ (padFirst m' (bobRow r)) ∈ C') ∧
      LinearIndependent (ZMod 2)
        (Sum.elim (fun r : RowIdx ℓ c => (hRows u v r, Υ (padFirst m' (bobRow r))))
          (fun j : Fin m' => ((0 : SympVec (Fin n)), h' j))) ∧
      (∀ x y : RowIdx ℓ c ⊕ Fin m',
        sp2 (Sum.elim (fun r : RowIdx ℓ c => (hRows u v r, Υ (padFirst m' (bobRow r))))
              (fun j : Fin m' => ((0 : SympVec (Fin n)), h' j)) x)
            (Sum.elim (fun r : RowIdx ℓ c => (hRows u v r, Υ (padFirst m' (bobRow r))))
              (fun j : Fin m' => ((0 : SympVec (Fin n)), h' j)) y) = 0) ∧
      Fintype.card (RowIdx ℓ c ⊕ Fin m') + k = n + (c + m')) := by sorry

end CatalyticQEC
