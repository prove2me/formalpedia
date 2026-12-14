-- Prove2me | Theorems.hex_c2.hex_b5.Thm_CatalyticQEC_canonical_codespace
-- name    : CatalyticQEC.canonical_codespace
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:11.93951+00:00
-- url     : https://prove2.me/theorems/c2b576b4-057d-5aa0-b1c2-4318c53f765e
-- title:
--   Canonical codespace stabilizers (Sec. 2.2, p. 14) (corrected: eigenvalues ±1 on rowspace(F_aug), +1 on its rows)
-- statement:
--   For all $k,\ell,c$, with $C_0=\mathrm{range}((U_0\otimes1_B)U_{\mathrm{app}})$: (i) $C_0$ is the joint $+1$ eigenspace of $G_0=\{N_w: w\text{ a row of }F_{\mathrm{aug}}\}$, i.e. of $I\otimes Z^{e_i}\otimes I\otimes I$, $I\otimes I\otimes Z^{e_j}\otimes Z^{e_j}$, $I\otimes I\otimes X^{e_j}\otimes X^{e_j}$; (ii) these operators commute pairwise; (iii) $\mathrm{rowspace}(F_{\mathrm{aug}})$ is isotropic; (iv) there are signs $\sigma(w)\in\{\pm1\}$, $\sigma=1$ on the rows of $F_{\mathrm{aug}}$, such that $C_0=\{\psi: N_w\psi=\sigma(w)\psi\ \forall w\in\mathrm{rowspace}(F_{\mathrm{aug}})\}$; (v) if $c\ge1$, $C_0$ is **not** the joint $+1$ eigenspace of $\{N_w:w\in\mathrm{rowspace}(F_{\mathrm{aug}})\}$, as printed.
--
--   Differences from the source:
--   - correction: "the codespace is … the simultaneous +1 eigenspace of {N_w : w ∈ rowspace(F_aug)}" → the joint eigenspace for eigenvalues σ(w) = ±1 with σ = 1 on the rows of F_aug; conjunct (v) states that the printed +1 form fails for c ≥ 1; reason: counterexample (c = 1, k = ℓ = 0): w = (Z⊗Z row) + (X⊗X row) ∈ rowspace(F_aug) has N_w = Y⊗Y with N(1|1) = Y (p. 4), and (Y⊗Y)|Φ⟩ = −|Φ⟩, so |Φ⟩ ∈ C_0 is not a +1 eigenvector; the paper's equivalent form with G_0 (rows only) is kept with +1
--   - encoding: rows of F_aug in (Z2)^{2(n+c)} and N_w on n + c qubits → pairs (Alice vector, Bob vector), N_{(w,b)} = N_w ⊗ N_b, symplectic product sp2 = sp + sp; reason: the (z|x) coordinates of (28) split by register; same operators
--   - encoding: Alice's n = k + ℓ + c qubits (message, ancilla |0⟩^{⊗ℓ}, ebit halves) and Bob's c qubits → Alice's qubits labelled Fin k ⊕ Fin ℓ ⊕ Fin c in this order, Bob's Fin c, ebit j pairs Alice's ebit half j with Bob's qubit j; reason: Lean convention for the register layout of p. 12; same code
-- source:
--   arXiv:quant-ph/0608027v2, Canonical codespace stabilizers (Sec. 2.2, p. 14), p. 14

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 2.2, canonical codespace (p. 14).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Canonical codespace** (Sec. 2.2, p. 14), corrected. `C_0 = range((U_0 ⊗ 1_B) U_app)` is the joint
`+1` eigenspace of the `ℓ + 2c` operators `G_0 = {N_w : w a row of F_aug}` (`I⊗Z^{e_i}⊗I⊗I`,
`I⊗I⊗Z^{e_j}⊗Z^{e_j}`, `I⊗I⊗X^{e_j}⊗X^{e_j}`), which commute; `rowspace(F_aug)` is isotropic; and `C_0` is
the joint eigenspace of `{N_w : w ∈ rowspace(F_aug)}` for eigenvalues `σ(w) ∈ {±1}` with `σ = 1` on the
rows. As printed ("the simultaneous `+1` eigenspace of `{N_w : w ∈ rowspace(F_aug)}`") the last clause is
false whenever `c ≥ 1` (`N_w = Y ⊗ Y` on an ebit, `(Y ⊗ Y)|Φ⟩ = -|Φ⟩`); the final conjunct records this. -/
theorem canonical_codespace (k ℓ c : ℕ) :
    ((codespace (canonEnc k ℓ c) : Set (Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)) =
        {ψ | ∀ r, augOp (canonF k ℓ c) r *ᵥ ψ = ψ}) ∧
    (∀ r r', augOp (canonF k ℓ c) r * augOp (canonF k ℓ c) r' =
        augOp (canonF k ℓ c) r' * augOp (canonF k ℓ c) r) ∧
    (∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
      ∀ w' ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
        sp2 w w' = 0) ∧
    (∃ σ : SympVec (CanonReg k ℓ c) × SympVec (Fin c) → ℂ,
      (∀ w, σ w = 1 ∨ σ w = -1) ∧ (∀ r, σ (canonF k ℓ c r, bobRow r) = 1) ∧
      (codespace (canonEnc k ℓ c) : Set (Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)) =
        {ψ | ∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
          pauli2 w *ᵥ ψ = σ w • ψ}) ∧
    (1 ≤ c →
      (codespace (canonEnc k ℓ c) : Set (Bits (CanonReg k ℓ c) × Bits (Fin c) → ℂ)) ≠
        {ψ | ∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun r => (canonF k ℓ c r, bobRow r))),
          pauli2 w *ᵥ ψ = ψ}) := by sorry

end CatalyticQEC
