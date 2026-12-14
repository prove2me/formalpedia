-- Prove2me | Theorems.hex_57.hex_16.Thm_AutLimits_proposition_8
-- name    : AutLimits.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:24:59.563135+00:00
-- url     : https://prove2.me/theorems/5716ba83-9807-5e4e-97fb-f14a674a4179
-- title:
--   Proposition 8 (p. 47) — Balanced logical space of PSD CSS codes and its properties
-- statement:
--   **Proposition 8** (arXiv:2609.19250v1, p. 47). For every ⟦n,k⟧ PSD CSS code with Rx = Cx∩Cx⊥, Rz = Cz∩Cz⊥, T = Cx∩Cz (= Rx∩Rz), W = Cx⊥∩Cz⊥ = (Cx+Cz)⊥: (1) every self-duality permutation maps Rx ↔ Rz and preserves T, so dim(Rx/T) = dim(Rz/T) =: m; (2) B := W/T has dimension k; (3) β_B([u],[v]) = uvᵀ is a well-defined symmetric bilinear form on B with radical (Rx+Rz)/T of dimension 2m, so B/rad(β_B) has dimension k − 2m and carries a nondegenerate induced form; (4) that induced form is alternating iff 1 ∈ Cx+Cz; (5) if 1 ∈ Cx+Cz then n, k and k − 2m are even.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: physical qubits [n] → an arbitrary finite type Q with n = |Q|; witnesses on Fin n; reason: relabelling qubits changes no instance
--   - encoding: CSS code C = C_x ⊕ C_z; CSS logical basis (L_x, L_z) → CSSCode (a StabilizerCode with C = {(x | z) : x ∈ C_x, z ∈ C_z}); IsCSSBasis L (X̄_i pure X, Z̄_i pure Z); reason: Definitions 34-36; same objects
--   - encoding: B = W/T, rad(β_B) = (R_x+R_z)/T, dim B/rad(β_B) = k − 2m, the induced forms → dim(W ⧸ T) = k; for u ∈ W: (u · v = 0 ∀ v ∈ W) ↔ u ∈ R_x + R_z; dim(R_x + R_z) = dim T + 2m; well-definedness of β_B on classes; alternation as u·u = 0 for all u ∈ W; reason: statements about the quotient forms written on representatives (the radical and alternation of the induced form are those of the form on W)
--   - encoding: m := dim(R_x/T) = dim(R_z/T) → mDim C = dim R_x − dim T (T ⊆ R_x), and dim R_x = dim R_z; reason: T ⊆ R_x, R_z, so the subtraction is exact
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 8, p. 47

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 8** (balanced logical space of PSD CSS codes; arXiv:2609.19250v1, p. 47). Let
`C` be an `⟦n, k⟧` PSD CSS code, `R_x = C_x ∩ C_x^⊥`, `R_z = C_z ∩ C_z^⊥`, `T = C_x ∩ C_z`,
`W = C_x^⊥ ∩ C_z^⊥` (Eq. (B52)). Then `T = R_x ∩ R_z` and:
1. every self-duality permutation maps `R_x ↔ R_z` and preserves `T`, so
   `dim(R_x/T) = dim(R_z/T) =: m`;
2. the balanced logical space `B := W/T` has dimension `k`;
3. the dot product induces a well-defined symmetric bilinear form `β_B([u], [v]) = u vᵀ` on `B`,
   whose radical is `(R_x + R_z)/T`, of dimension `2m`; so `B/rad(β_B)` has dimension `k - 2m`
   (and carries the induced nondegenerate form);
4. the induced form on `B/rad(β_B)` is alternating iff `1 ∈ C_x + C_z`;
5. if `1 ∈ C_x + C_z`, then `n`, `k` and `k - 2m` are even. -/
theorem proposition_8 {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : IsPSD C) :
    Tcap C = Rx C ⊓ Rz C ∧
    (∀ π : Equiv.Perm Q, C.cx.map (permVec π) = C.cz → C.cz.map (permVec π) = C.cx →
      (Rx C).map (permVec π) = Rz C ∧ (Rz C).map (permVec π) = Rx C ∧
      (Tcap C).map (permVec π) = Tcap C) ∧
    Module.finrank (ZMod 2) (Rx C) = Module.finrank (ZMod 2) (Rz C) ∧
    Tcap C ≤ Wsp C ∧
    Module.finrank (ZMod 2) (Wsp C ⧸ (Tcap C).comap (Wsp C).subtype) = k ∧
    (∀ u ∈ Wsp C, ∀ u' ∈ Wsp C, ∀ v ∈ Wsp C, ∀ v' ∈ Wsp C, u - u' ∈ Tcap C → v - v' ∈ Tcap C →
      dotForm Q u v = dotForm Q u' v') ∧
    Rx C ⊔ Rz C ≤ Wsp C ∧
    (∀ u ∈ Wsp C, (∀ v ∈ Wsp C, dotForm Q u v = 0) ↔ u ∈ Rx C ⊔ Rz C) ∧
    Module.finrank (ZMod 2) ↥(Rx C ⊔ Rz C) = Module.finrank (ZMod 2) (Tcap C) + 2 * mDim C ∧
    ((∀ u ∈ Wsp C, dotForm Q u u = 0) ↔ onesVec Q ∈ C.cx ⊔ C.cz) ∧
    (onesVec Q ∈ C.cx ⊔ C.cz → Even (Fintype.card Q) ∧ Even k ∧ Even (k - 2 * mDim C)) := by sorry

end AutLimits
