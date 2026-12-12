-- Prove2me | Theorems.hex_b5.hex_d0.Thm_HILL_PRG_pseudoentropy_to_prg_with_advice
-- name    : HILL.PRG.pseudoentropy_to_prg_with_advice
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:03.53149+00:00
-- url     : https://prove2.me/theorems/b5d05b07-4191-50fb-8f55-7e359c6629de
-- title:
--   Theorem 4.14 — pseudoentropy gives a PRG (existential form)
-- statement:
--   Let $f:\{0,1\}^{t_n}\to\{0,1\}^{\ell_n}$ be a mildly nonuniform pseudoentropy generator with advice $a_n$ and pseudoentropy $s_n$, where $s_n$ is a (real-valued) polynomial parameter: some P-samplable ensemble indistinguishable from $f$ has Shannon entropy at least $t_n+s_n$. Then there is a mildly nonuniform pseudorandom generator using the same advice:
--
--   $$
--   \mathrm{PEG}(f,a,s)\ \Longrightarrow\ \exists\, g\ \text{with}\ g:\{0,1\}^{t'_n}\to\{0,1\}^{\ell'_n},\ \ell'_n>t'_n,\ g(a_n,\cdot)\ \text{pseudorandom}.
--   $$
--
--   This is Theorem 4.14 (via Construction 4.13, hashing $k_n$ independent copies of $f$), applied in the mildly nonuniform setting that the paper declares analogous for all its definitions (p. 1370), with no restriction on the seed length $t_n$ and no computability assumption on $s_n$ beyond being a polynomial parameter.
--
--   **Formalization Note** The hypotheses are the model's `PolyParam s` and `IsPseudoentropyGen F a s`; the conclusion is `IsPRG G a`.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, p. 1370 (mildly nonuniform versions), p. 1380 Construction 4.13 and Theorem 4.14; https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model

namespace HILL.PRG

/-- Theorem 4.14, existential form: a pseudoentropy generator with any polynomial
surplus yields a PRG that uses the same integer advice. -/
theorem pseudoentropy_to_prg_with_advice (F : FunEns) (a : ℕ → ℕ) (s : ℕ → ℝ)
    (hs : PolyParam s) (hPseudo : IsPseudoentropyGen F a s) :
    ∃ G : FunEns, IsPRG G a := by sorry

end HILL.PRG
