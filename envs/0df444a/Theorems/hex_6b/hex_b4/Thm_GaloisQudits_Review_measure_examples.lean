-- Prove2me | Theorems.hex_6b.hex_b4.Thm_GaloisQudits_Review_measure_examples
-- name    : GaloisQudits.Review.measure_examples
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:51.043065+00:00
-- url     : https://prove2.me/theorems/6bb46c26-f43a-5795-ac07-72407cc91ba3
-- title:
--   Sec. 3.3.1-3.3.2, Eqs. (122)-(123) — measuring $X$ and $XX$ on qubits
-- statement:
--   Let $B$ and $B_X=(b^{(X)}_i)_{i<s}$ be $\mathbb F_2$-bases of $\mathbb F_q$. Then
--
--   1. the strings $D_B(b^{(X)}_i)\in\mathbb F_2^s$ are linearly independent and span $\mathbb F_2^s$, so they form a basis (Eq. (122));
--   2. for $\mathbf B=(B,B)$ and $v=(1,1)\in\mathbb F_q^2$, $D_{\mathbf B}(b^{(X)}_iv)=(D_B(b^{(X)}_i),D_B(b^{(X)}_i))$ (Eq. (123)).
--
--   So measuring the qudit $X$ (resp. $XX$) amounts to measuring $s$ independent qubit $X$-type (resp. pairwise $XX$) operators.
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 3.3.1-3.3.2, Eqs. (122)-(123), p. 19

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 3.3.1-3.3.2, Eqs. (122)-(123) (arXiv:2605.18981v1, p. 19): for any bases `B`, `B_X` of
`F_q`, the strings `D_B(b^{(X)}_i)` form an `F₂`-basis of `F₂^s`, and for `𝐁 = (B, B)` and
`v = (1, 1)`, `D_𝐁(b^{(X)}_i v) = (D_B(b^{(X)}_i), D_B(b^{(X)}_i))`. -/
theorem measure_examples {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {s : ℕ} (B BX : Module.Basis (Fin s) (ZMod 2) F) :
    LinearIndependent (ZMod 2) (fun i => DB B (BX i)) ∧
    Submodule.span (ZMod 2) (Set.range fun i => DB B (BX i)) = ⊤ ∧
    (∀ (i : Fin s) (j : Fin 2) (t : Fin s),
      DBvec (fun _ : Fin 2 => B) (BX i • (fun _ => (1 : F))) (j, t) = DB B (BX i) t) := by sorry

end GaloisQudits.Review
