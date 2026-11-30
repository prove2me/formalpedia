-- Prove2me | Theorems.hex_b3.hex_9b.Thm_MultiplierAssoc206_Resolution_Infra_assoc_refutable
-- name    : MultiplierAssoc206.Resolution.Infra.assoc_refutable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:58.044127+00:00
-- url     : https://prove2.me/theorems/b39bf7ea-61a4-5bd7-abcc-291c73821493
-- title:
--   $\mathsf{Assoc}_n$ has a resolution refutation
-- statement:
--   Let $(\mathrm{Mul}_n)_n$ be a family of exact multiplier encodings (Definition 2.3 of the source). Then for every $n$ the associativity formula $\mathsf{Assoc}_n$ (Definition 3.1), which asserts $(xy)z\neq x(yz)$ for $n$-bit inputs $x,y,z$, is unsatisfiable, and therefore it has a resolution refutation.
--
--   This guarantees that $\mathrm{size}_{\mathrm{Res}}(\mathsf{Assoc}_n)$ is the length of an actual refutation, so a lower bound on it is meaningful.
--
--   **Formalization Note** Unsatisfiability follows from exactness (every satisfying assignment computes the four products correctly, and $(xy)z=x(yz)$ as integers forces all miter variables to $0$), and the refutation then exists by completeness of resolution.
-- source:
--   Liew, Associativity of Multiplication Is Hard for Resolution (STOC 2027 #206), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/206.pdf, Definition 3.1, p.5 ("The unsatisfiable formula Assoc_n")

import Mathlib
import Definitions.hex_b6.hex_39.Def_MultiplierAssoc206_Resolution_Assoc

namespace MultiplierAssoc206.Resolution.Infra

open MultiplierAssoc206.Resolution

/-- For every family of exact multiplier encodings and every `n`, the associativity formula
`Assoc_n` is unsatisfiable and hence has a resolution refutation. -/
theorem assoc_refutable (Mul : (n : ℕ) → MulEncoding n) (hMul : ∀ n, (Mul n).IsExact)
    (n : ℕ) : ∃ π : List (Clause (AVar Mul n)), IsRefutation (Assoc Mul n) π := by sorry

end MultiplierAssoc206.Resolution.Infra
