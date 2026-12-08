-- Prove2me | Theorems.hex_7e.hex_b6.Thm_CatalyticQEC_theorem_2_4
-- name    : CatalyticQEC.theorem_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:52.333571+00:00
-- url     : https://prove2.me/theorems/7eb611eb-c551-51c7-8a71-7117e7973abd
-- title:
--   Theorem 2.4 — the EAQEC code of any symplectic code C: error-correcting conditions, codespace as a joint eigenspace of G, syndrome decoding
-- statement:
--   Let $C\le(\mathbb Z_2)^{2n}$ and let $(u_i,v_i)$ be a symplectic basis of $(\mathbb Z_2)^{2n}$ (indexed $1..k$, $k+1..k+\ell$, $k+\ell+1..n$) such that $R=(u_{k+1},\dots,u_n,v_{k+\ell+1},\dots,v_n)$ is a basis of $C^\perp$ (Theorem 1.1); let $H$ have the rows $R$, $H_I$ its first $\ell$ rows, $H_{\mathrm{aug}}=(H,B)$ with $B$ of (27), and $G=\{N_w:w\text{ a row of }H_{\mathrm{aug}}\}$ (acting on Alice's $n$ and Bob's $c$ qubits). Then there is an $[[n,k;c]]$ EAQEC encoder, an isometry $U_{\mathrm{enc}}$ from the $k$ message qubits and Alice's $c$ ebit halves into $n$ qubits, and signs $\lambda_w\in\{\pm1\}$ such that:
--
--   1. for every error set $S$ whose distinct elements satisfy i) $u-u'\notin C$ or ii) $u-u'\in\mathrm{iso}(C^\perp)$, there is a CPTP decoder $D$ with $D\circ(\hat N_u\otimes\mathrm{id}_B)\circ(\hat U_{\mathrm{enc}}\otimes\mathrm{id}_B)\circ\hat U_{\mathrm{app}}=\mathrm{id}^{\otimes k}$ for all $u\in S$; equivalently, $w\notin C\iff H\odot w^T\neq0^T$ and $\mathrm{iso}(C^\perp)=\mathrm{rowspace}(H_I)$;
--   2. the codespace $\mathcal C=(U_{\mathrm{enc}}\otimes1_B)U_{\mathrm{app}}(\mathcal H^{\otimes k})$ is the simultaneous eigenspace $\{\psi: N_w\psi=\lambda_w\psi\ \forall w\}$ of the ordered set $G$, whose elements commute;
--   3. after an error $N_u$, every $N_w\in G$ acts on $(N_u\otimes1_B)\psi$, $\psi\in\mathcal C$, as $\lambda_w(-1)^{r_w}$ with $r=H\odot u^T$ (so simultaneously measuring $G$ yields the reduced syndrome (34)), and for $u,u'\in S$ with the same syndrome, $N_{u'}N_u$ acts on $\mathcal C$ as a phase, so $\hat N_{u'}$ undoes the error.
--
--   Differences from the source:
--   - reading: the data C, k̂, c, ℓ, k, H, H_I of the paragraph before the theorem (p. 15) → hypothesis IsParityCheckBasis C u v: (u, v) a symplectic basis and the rows hRows u v (= R) a basis of C^⊥; ℓ, c, k are determined by it; reason: the theorem's objects are fixed on p. 15; every admissible basis is allowed
--   - encoding: basis indices i = 1..n split as 1..k, k+1..k+ℓ, k+ℓ+1..n → index type Fin k ⊕ Fin ℓ ⊕ Fin c (n = k + ℓ + c follows from the basis hypothesis); reason: Lean convention; same ordered set R
--   - reading: "It can correct the error set S defined by: …" → for every S satisfying the condition there is a decoder D (depending on S); the encoder does not depend on S; reason: the proof's decoder D = D_0 ∘ Û_Υ depends on S through α, β of Prop. 2.2; U_enc = U_Υ^{−1} U_0 does not
--   - reading: "is a simultaneous eigenspace of the ordered set G" → the codespace equals the joint eigenspace for eigenvalues λ_w = ±1, and the elements of G commute; reason: by dimension count the codespace is the whole joint eigenspace; eigenvalues are ±1, not all +1, because U_Υ maps N_w to N_{Υ(w)} only up to phase; commutation is what makes the simultaneous measurement of clause 3 possible
--   - reading: clause 3: "the reduced error syndrome r = H ⊙ u^T is obtained by simultaneously measuring the observables from G. Bob finds a u satisfying (34) and performs N̂_u to undo the error" → (a) for every u and every codeword ψ, N_w (N_u ⊗ 1)ψ = λ_w (−1)^{r_w} (N_u ⊗ 1)ψ; (b) for u, u′ ∈ S with equal syndromes, (N_{u′} ⊗ 1)(N_u ⊗ 1) acts on the codespace as a phase; reason: the measurement statistics are determined by the eigenvalues; Bob's u′ ranges over S (an error outside S with the same syndrome is not undone)
--   - encoding: H_aug = (H, B) rows in (Z2)^{2(n+c)}, N_w on n + c qubits → G_r = N_{H_r} ⊗ N_{B_r} (augOp), Bob's part of each row given by bobRow; reason: Lean convention; same operators
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Theorem 2.4, p. 15

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Theorem 2.4 (p. 15).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Theorem 2.4** (p. 15). Let `C ≤ (Z₂)^{2n}` and let `(u_i, v_i)` be a symplectic basis of `(Z₂)^{2n}`
(Theorem 1.1) such that `R = (u_{k+1}, …, u_n, v_{k+ℓ+1}, …, v_n)` is a basis of `C^⊥`; `H` has the rows `R`,
`H_I` its first `ℓ` rows, `H_aug = (H, B)`, `G = {N_w : w a row of H_aug}`. Then there is an `[[n, k; c]]`
EAQEC encoder `U_enc` (an isometry from the `k` message qubits and Alice's `c` ebit halves to `n` qubits)
such that:
2. the codespace `(U_enc ⊗ 1_B) U_app (H^{⊗k})` is the joint eigenspace of the (commuting) ordered set `G`
   for eigenvalues `λ_w = ±1`;
1. for every error set `S` whose distinct elements satisfy i) `u - u' ∉ C` or ii) `u - u' ∈ iso(C^⊥)`, some
   CPTP decoder `D` corrects every `u ∈ S`, and the equivalent forms hold: `w ∉ C ⟺ H ⊙ w^T ≠ 0`,
   `iso(C^⊥) = rowspace(H_I)`;
3. after an error `N_u` the observables of `G` take the values `λ_w (-1)^{(H ⊙ u^T)_w}` on the whole
   codespace (so measuring `G` yields the reduced syndrome `r = H ⊙ u^T`), and for `u, u' ∈ S` with the same
   syndrome `N_{u'}` undoes `N_u` on the codespace up to a phase. -/
theorem theorem_2_4 {n k ℓ c : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n)))
    (u v : CanonReg k ℓ c → SympVec (Fin n)) (hb : IsParityCheckBasis C u v) :
    ∃ Uenc : Matrix (Bits (Fin n)) (Bits (Fin k) × Bits (Fin c)) ℂ, IsIsometry Uenc ∧
    ∃ lam : RowIdx ℓ c → ℂ, (∀ r, lam r = 1 ∨ lam r = -1) ∧
      ((codespace (eaEncIso Uenc) : Set (Bits (Fin n) × Bits (Fin c) → ℂ)) =
        {ψ | ∀ r, augOp (hRows u v) r *ᵥ ψ = lam r • ψ}) ∧
      (∀ r r', augOp (hRows u v) r * augOp (hRows u v) r' =
        augOp (hRows u v) r' * augOp (hRows u v) r) ∧
      (∀ S : Set (SympVec (Fin n)),
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x - y ∉ C ∨ x - y ∈ iso (perp C)) →
        (∃ D : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)),
          IsCPTP D ∧ ∀ x ∈ S, CorrectsPauliError (eaEncIso Uenc) D x) ∧
        ∀ x ∈ S, ∀ y ∈ S, syndrome (hRows u v) x = syndrome (hRows u v) y →
          ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ ψ ∈ codespace (eaEncIso Uenc),
            (pauliN y ⊗ₖ (1 : Matrix (Bits (Fin c)) (Bits (Fin c)) ℂ)) *ᵥ
              ((pauliN x ⊗ₖ (1 : Matrix (Bits (Fin c)) (Bits (Fin c)) ℂ)) *ᵥ ψ) = θ • ψ) ∧
      (∀ w : SympVec (Fin n), w ∉ C ↔ syndrome (hRows u v) w ≠ 0) ∧
      iso (perp C) = Submodule.span (ZMod 2) (Set.range (hIRows u v)) ∧
      (∀ x : SympVec (Fin n), ∀ ψ ∈ codespace (eaEncIso Uenc), ∀ r,
        augOp (hRows u v) r *ᵥ
            ((pauliN x ⊗ₖ (1 : Matrix (Bits (Fin c)) (Bits (Fin c)) ℂ)) *ᵥ ψ) =
          (lam r * (-1 : ℂ) ^ (syndrome (hRows u v) x r).val) •
            ((pauliN x ⊗ₖ (1 : Matrix (Bits (Fin c)) (Bits (Fin c)) ℂ)) *ᵥ ψ)) := by sorry

end CatalyticQEC
