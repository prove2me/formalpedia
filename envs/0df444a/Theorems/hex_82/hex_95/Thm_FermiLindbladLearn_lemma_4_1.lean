-- Prove2me | Theorems.hex_82.hex_95.Thm_FermiLindbladLearn_lemma_4_1
-- name    : FermiLindbladLearn.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:26.506468+00:00
-- url     : https://prove2.me/theorems/82952973-9d2f-588b-8c3e-848b5c27a4d8
-- title:
--   Lemma 4.1 — norm stability under fermionic extension: $\|\mathcal T_{\mathrm{ext}}\|_{2\to2}=\|\mathcal T\|_{2\to2}$, $\|\mathcal T_{\mathrm{ext}}(X)\|_1\le\|\mathcal T\|_\diamond\|X\|_1$
-- statement:
--   Let $\mathcal T$ be a parity-covariant linear map on the $m$-mode CAR algebra and $\mathcal T_{\mathrm{ext}}$ its fermionic extension (22) by $n$ idle modes (ordered after the system). Then (i) $\|\mathcal T_{\mathrm{ext}}\|_{2\to2}=\|\mathcal T\|_{2\to2}$; (ii) $\|\mathcal T_{\mathrm{ext}}(X)\|_1\le\|\mathcal T\|_\diamond\|X\|_1$ for every operator $X$ on the enlarged algebra; (iii) for parity-covariant Lindbladians $\mathcal L,\mathcal K$ and every $t\ge0$, $\|e^{t\mathcal L_{\mathrm{ext}}}-e^{t\mathcal K_{\mathrm{ext}}}\|_{1\to1}\le t\|\mathcal L-\mathcal K\|_\diamond$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: parity-covariant Lindbladian → `IsParityCov L ∧ IsLindbladian L` (`e^{tL}` completely positive and trace preserving for all `t ≥ 0`); reason: a Lindbladian is the generator of a CPTP semigroup (GKSL); same instances
--   - encoding: diamond norm $\|\cdot\|_\diamond$ → the published `diamond` (supremum of $\|(\mathcal T\otimes\mathrm{id})(X)\|_1/\|X\|_1$ with an ancilla of the system's dimension); reason: an ancilla of the system's dimension attains the completely bounded trace norm; same value
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 4.1, p. 9

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 4.1 (Norm stability under fermionic extension), arXiv:2610.00448v1, p. 9. Let `T` be a
parity-covariant linear map on the `m`-mode CAR algebra and `T_ext` its fermionic extension (22)
by `n` idle modes. Then (i) `‖T_ext‖_{2→2} = ‖T‖_{2→2}`; (ii) `‖T_ext(X)‖₁ ≤ ‖T‖_◇ ‖X‖₁` for every
operator `X` on the enlarged algebra; (iii) for parity-covariant Lindbladians `L`, `K`,
`‖e^{tL_ext} − e^{tK_ext}‖_{1→1} ≤ t ‖L − K‖_◇` for every `t ≥ 0`. -/
theorem lemma_4_1 {m : ℕ} (n : ℕ) :
    (∀ T : SOp m, IsParityCov T → norm22 (ext n T) = norm22 T) ∧
    (∀ T : SOp m, IsParityCov T → ∀ X : MOp (m + n),
      QAlgorithms.traceNorm (app (ext n T) X) ≤ diamond T * QAlgorithms.traceNorm X) ∧
    (∀ L K : SOp m, IsParityCov L → IsLindbladian L → IsParityCov K → IsLindbladian K →
      ∀ t : ℝ, 0 ≤ t →
        norm11 (evolution (ext n L) t - evolution (ext n K) t) ≤ t * diamond (L - K)) := by sorry

end FermiLindbladLearn
