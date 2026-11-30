-- Prove2me | Theorems.hex_b8.hex_4f.Thm_CEPolytopeHard_Red_polyTime_length
-- name    : CEPolytopeHard.Red.polyTime_length
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:09.534464+00:00
-- url     : https://prove2.me/theorems/b84fd81c-6533-5527-833b-a859a944d793
-- title:
--   Outputs of polynomial-time maps have polynomial length
-- statement:
--   If $f:\Sigma_1^*\to\Sigma_2^*$ is computable in polynomial time by a one-tape Turing machine (in the sense of Cook's Clay problem description), then there is $k$ with
--   $$|f(x)|\le |x|^k+k\qquad\text{for every input }x.$$
--
--   A machine that halts within $|x|^k+k$ steps can write only that many squares. This bounds the encoding length $N$ of the game produced by the reduction of Theorem 4 by a polynomial in the input length.
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), p.25 ("N = poly(n)"); machine model of Cook, The P versus NP problem, Appendix

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **Polynomial-time maps have polynomially bounded outputs.** A machine running `|x|^k + k`
steps writes at most that many squares, so the output of a polynomial-time computable map
(Cook, *The P versus NP problem*, Appendix; the public `CookPvsNP.PolyTimeComputable`) has length
polynomial in the input length. Used to bound the encoding length `N` of the game of Theorem 4
(Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, arXiv:2605.17665, p.25: "N = poly(n)"). -/
theorem polyTime_length {Sym₁ Sym₂ : Type} (f : List Sym₁ → List Sym₂)
    (hf : CookPvsNP.PolyTimeComputable f) : ∃ k : ℕ, ∀ x, (f x).length ≤ x.length ^ k + k := by sorry

end CEPolytopeHard.Red
