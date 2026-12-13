-- Prove2me | Theorems.hex_8f.hex_8d.Thm_QBehNSA_proposition_S13
-- name    : QBehNSA.proposition_S13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:54.505374+00:00
-- url     : https://prove2.me/theorems/8f8d04f0-d387-5f27-9d83-3c0d5a13606e
-- title:
--   Proposition S13 — no $p_\alpha$ with $1<\alpha<2$ is Bell local, yet its correlators have a local model
-- statement:
--   For every $\alpha$ with $1<\alpha<2$: $p_\alpha$ is not Bell local, and nevertheless its matrix of binary correlators $C_{ij}=\sum_{a,b}(-1)^{a+b}p_\alpha(a,b\mid i,j)$ admits a local model: some Bell local behavior has the same correlators $C_{ij}$ for all $i,j$.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - reading: "its matrix of binary correlators admits a local model" → there is a Bell local behavior $q$ with $C_{ij}(q)=C_{ij}(p_\alpha)$ for all $i,j$; reason: the proof (p. 12) exhibits a local behavior (shared random sign strings) with exactly these correlators
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Proposition S13, p. 11

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet

namespace QBehNSA

/-- **Proposition S13 (Nonlocal behavior with local correlators).** arXiv:2609.18865v1,
Proposition S13, p. 11. For every `α` with `1 < α < 2`, `p_α` is not Bell local; nevertheless its
matrix of binary correlators `C_ij = Σ_{a,b} (−1)^{a+b} p_α(a,b|i,j)` admits a local model: some
Bell local behavior has the same correlators for all `i, j`. -/
theorem proposition_S13 (α : ℝ) (h1 : 1 < α) (h2 : α < 2) :
    curve α ∉ LocalSet (Fin 4) (Fin 4) 2 2 ∧
      ∃ q ∈ LocalSet (Fin 4) (Fin 4) 2 2, ∀ i j, correlator q i j = correlator (curve α) i j := by sorry

end QBehNSA
