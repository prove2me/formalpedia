-- Prove2me | Theorems.hex_a7.hex_23.Thm_DepthOneCSS_tess_basis
-- name    : DepthOneCSS.tess_basis
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:13:51.18999+00:00
-- url     : https://prove2.me/theorems/a723c848-f314-5e97-92cc-773faad61193
-- title:
--   Tesseract logical operators — weight-four logicals are planes, the 140 planes are logical, and the square operators $\bar X_I,\bar Z_I$ form a symplectic basis
-- statement:
--   The tesseract (Eq. (1)) is a $[[16,6,4]]$ CSS code. Every nontrivial logical operator of weight four is supported on a plane $\{x,x+u,x+v,x+u+v\}$ ($u,v\in\mathbb F_2^4$ distinct and nonzero); conversely $X$ and $Z$ on each plane are nontrivial logical operators, and there are exactly 140 planes. Among them are the 24 squares (two coordinates fixed). The square operators $\bar X_I=X(\{x:x_i=0,\ i\in I\})$, $\bar Z_I=Z(\{x:x_j=0,\ j\notin I\})$, for the six two-element subsets $I\subset\{1,2,3,4\}$, are nontrivial logicals on squares, and $\bar X_I$ anticommutes with $\bar Z_J$ exactly when $I=J$: they form a symplectic basis of the six logical qubits.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - reading: 'every weight-four logical operator' → every nontrivial logical X(a)Z(b) (mixed X/Z allowed) whose support has four qubits; reason: the paper does not restrict to pure X or Z type; the pure cases are included
--   - encoding: 'the 140 planes', 'the 24 squares' → Set.ncard of {P | IsPlane P} = 140 and of {P | IsSquare P} = 24; reason: counting the sets of qubits
--   - reading: 'form a symplectic basis' → X̄_I ∈ L_X, Z̄_I ∈ L_Z, X̄_I · Z̄_J = 1 iff I = J, and the code has k = 6; reason: six pairs with this pairing in a six-qubit code are a basis modulo stabilizers
-- source:
--   arXiv:2610.06730v1, Tesseract logical operators (Section II, PDF 2), p. 2

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Tesseract logical operators (Sec. II, pp. 2-3; Eqs. (1)-(2)). The tesseract is a `[[16,6,4]]`
code. Every weight-four logical operator is supported on a plane `{x, x+u, x+v, x+u+v}` (`u, v`
distinct and nonzero); conversely `X` and `Z` on each of the 140 planes are logical operators.
Among the planes are the 24 squares (two coordinates fixed), and the square operators
`X̄_I = X({x : xᵢ = 0, i ∈ I})`, `Z̄_I = Z({x : xⱼ = 0, j ∉ I})` (`I` a two-element subset of
`{1,2,3,4}`) form a symplectic basis: `X̄_I` anticommutes with `Z̄_J` exactly when `I = J`. -/
theorem tess_basis :
    tesseract.IsValid ∧ tesseract.numLogical = 6 ∧ tesseract.dist = 4 ∧
    (∀ a b : BVec TVert, tesseract.IsNontrivialLogical a b → (pauliSupp a b).card = 4 →
      IsPlane (pauliSupp a b)) ∧
    (∀ P, IsPlane P → ind P ∈ tesseract.LX ∧ ind P ∈ tesseract.LZ) ∧
    {P : Finset TVert | IsPlane P}.ncard = 140 ∧
    {P : Finset TVert | IsSquare P}.ncard = 24 ∧ (∀ P, IsSquare P → IsPlane P) ∧
    (∀ I : TPair, tessXbar I ∈ tesseract.LX ∧ tessZbar I ∈ tesseract.LZ ∧
      IsSquare (supp (tessXbar I)) ∧ IsSquare (supp (tessZbar I))) ∧
    (∀ I J : TPair, tessXbar I ⬝ᵥ tessZbar J = 1 ↔ I = J) := by sorry

end DepthOneCSS
