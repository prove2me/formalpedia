-- Prove2me | Theorems.hex_a6.hex_97.Thm_DepthOneCSS_const_depth
-- name    : DepthOneCSS.const_depth
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:08.964243+00:00
-- url     : https://prove2.me/theorems/a697cf33-fca2-5da2-889a-d08efdba579a
-- title:
--   Constant-depth circuits — a depth-$\Delta$ circuit is one layer on its connected components; faulty merged gates and light-cone faults
-- statement:
--   Let $C$ be a circuit of $\Delta$ layers of disjoint unitary native gates of width at most $\ell$ and $Q$ a positive CSS code. (a) $C$ equals one depth-one layer whose gate supports are the connected components of the union of its gate supports. (b) One arbitrary faulty merged gate is correctable when $d\ge2\ell_{\mathrm{eff}}+1$, $\ell_{\mathrm{eff}}$ the size of the largest component; (c) in general exactly when the partition into components has $d_{\mathrm{part}}\ge3$. (d) Replacing one original gate by an arbitrary unitary on its support multiplies the circuit by an error supported on at most $\ell^\Delta$ qubits (its forward light cone), and (e) the set of all such errors is correctable when $d\ge2\ell^\Delta+1$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - reading: arbitrary faults on s parts are (always) correctable → the Knill–Laflamme conditions P E†F P = c_{E,F} P hold for all operators E, F supported on the union of at most s parts (written with matrix elements between code vectors); reason: the quantum error-correction conditions the paper invokes (Appendix A 4)
--   - reading: 'a fault of one of the original gates … spreads through its forward light cone' → the gate replaced by an arbitrary unitary on its support; the effective error is (faulty circuit)·(ideal circuit)†; reason: a faulty native gate applies an arbitrary operation on its support (p. 3)
-- source:
--   arXiv:2610.06730v1, Constant-depth circuits (Appendix A 4, PDF 17), p. 17

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_8b.hex_47.Def_DepthOneCSS_Circuit

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Constant-depth circuits (Appendix A 4, p. 17). Let `C` be a circuit of `Δ` layers of disjoint
unitary native gates of width at most `ℓ`, and `Q` a CSS code.
(a) `C` equals one depth-one layer whose gate supports are the connected components of the union
of its gate supports (the merged native gate on a component is the restriction of the circuit).
(b) One arbitrary faulty merged gate is correctable when `d ≥ 2 ℓ_eff + 1`, `ℓ_eff` the size of the
largest component, and (c) in general exactly when the partition into components has
`d_part ≥ 3`.
(d) A fault of one original gate (the gate replaced by an arbitrary unitary on its support)
multiplies the circuit by an error supported on at most `ℓ^Δ` qubits (its forward light cone), so
(e) such faults are correctable when `d ≥ 2 ℓ^Δ + 1`. -/
theorem const_depth {ι : Type*} [Fintype ι] [DecidableEq ι] {Δ ℓ : ℕ} (C : NCircuit ι Δ)
    (hC : C.IsWellFormed ℓ) (Q : CSSCode ι) (hQ : Q.IsValid) :
    (∃ U : (c : Finset ι) → Matrix ({i // componentOf C i = c} → ZMod 2)
        ({i // componentOf C i = c} → ZMod 2) ℂ,
      circuitOp C = partLayer (componentOf C) U) ∧
    (((2 * effWidth C + 1 : ℕ) : ℕ∞) ≤ Q.dist →
      KLCorrectable Q (errorsOnParts (componentOf C) 1)) ∧
    (KLCorrectable Q (errorsOnParts (componentOf C) 1) ↔ 3 ≤ Q.partDist (componentOf C)) ∧
    (∀ (t : Fin Δ) (k : ℕ) (hk : k < (C t).length) (g' : NGate ι),
      g'.supp = ((C t)[k]'hk).supp → g'.IsUnitaryGate →
        ∃ A : Finset ι, A.card ≤ ℓ ^ Δ ∧
          SupportedOn A (circuitOp (C.replaceGate t k g') * (circuitOp C)ᴴ)) ∧
    (((2 * ℓ ^ Δ + 1 : ℕ) : ℕ∞) ≤ Q.dist →
      KLCorrectable Q {E | ∃ (t : Fin Δ) (k : ℕ) (hk : k < (C t).length) (g' : NGate ι),
        g'.supp = ((C t)[k]'hk).supp ∧ g'.IsUnitaryGate ∧
        E = circuitOp (C.replaceGate t k g') * (circuitOp C)ᴴ}) := by sorry

end DepthOneCSS
