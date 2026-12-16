-- Prove2me | Theorems.hex_aa.hex_82.Thm_Werner2Copy_lemma_3_3
-- name    : Werner2Copy.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:58.954164+00:00
-- url     : https://prove2.me/theorems/aa8229b9-b0af-5011-a2fe-8797cd9c19f0
-- title:
--   Lemma 3.3 — first variation (17) of the HS kernel and $\langle\mathcal Q_V,D\mathcal Q_V[W]\rangle_{HS}=-\tfrac1{\sqrt2}\langle g_V,W\rangle_{\mathcal K}$ (18)
-- statement:
--   For any three pairs $V,V',W\in\mathcal K$,
--
--   $$
--   \langle\mathcal Q_V,D\mathcal Q_{V'}[W]\rangle_{HS}=\tfrac12\Big(\mathrm{Tr}(U_V^*U_{V'})\,\mathrm{Tr}(U_V^*U_W)+\mathrm{Tr}(U_V^*U_{V'}U_V^*U_W)-\langle S_{V'}V,S_VW\rangle_{\mathcal K}\Big).\tag{17}
--   $$
--
--   In particular, for a Hilbert–Schmidt orthonormal pair $V$ and $W\in V^\perp$, $\langle\mathcal Q_V,D\mathcal Q_V[W]\rangle_{HS}=-\tfrac1{\sqrt2}\langle g_V,W\rangle_{\mathcal K}$. (18)
--
--   Differences from the source:
--   - encoding: $Q_V$, $DQ_V[W]$ as operators on $\mathbb C^2\vee\mathbb C^2$ and $\langle A,B\rangle_{HS}=\mathrm{Tr}(A^*B)$ on that subspace → maps on all of $\mathbb C^2\otimes\mathbb C^2$, with $\langle A,B\rangle_{HS}=\sum_\xi\langle A\xi,B\xi\rangle$ over the orthonormal basis $\xi_{11},\xi_{12},\xi_{22}$ of $\mathbb C^2\vee\mathbb C^2$ (`hsInnerSym`, `hsNormSqSym`); reason: the HS inner product of the restrictions is basis independent; this is the basis of the paper's proof (p. 10), so only values on $\mathbb C^2\vee\mathbb C^2$ enter
--   - encoding: pairs $V=(V_1,V_2)$ indexed by $1,2$ → `KSp d = Fin 2 → Matrix (Fin d) (Fin d) ℂ`, indices $0,1$; $S_V^*$ written explicitly as $Z\mapsto(V_iZ_1+Z_2V_i)_i$; reason: re-indexing; the explicit formula is the adjoint of $S_V$ for $\langle\cdot,\cdot\rangle_K$
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Lemma 3.3, p. 11

import Mathlib
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
import Definitions.hex_60.hex_b4.Def_Werner2Copy_K
import Definitions.hex_58.hex_48.Def_Werner2Copy_QV

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Lemma 3.3** (first variation), arXiv:2607.21367v3, p. 11. For any `V, V′, W ∈ K`,
`⟨Q_V, DQ_{V′}[W]⟩_HS = ½(Tr(U_V* U_{V′}) Tr(U_V* U_W) + Tr(U_V* U_{V′} U_V* U_W) − ⟨S_{V′} V, S_V W⟩_K)`
(Eq. (17)); for a Hilbert–Schmidt orthonormal pair `V` and `W ∈ V⊥`,
`⟨Q_V, DQ_V[W]⟩_HS = −(1/√2) ⟨g_V, W⟩_K` (Eq. (18)). -/
theorem lemma_3_3 (d : ℕ) :
    (∀ V V' W : KSp d, hsInnerSym (QV V) (DQ V' W) =
      (1 / 2 : ℂ) * (trace ((UV V)ᴴ * UV V') * trace ((UV V)ᴴ * UV W) +
        trace ((UV V)ᴴ * UV V' * ((UV V)ᴴ * UV W)) - innerK (SOp V' V) (SOp V W))) ∧
    (∀ V W : KSp d, IsHSOrthonormal V → innerK V W = 0 →
      hsInnerSym (QV V) (DQ V W) = -((Real.sqrt 2 : ℂ))⁻¹ * innerK (gV V) W) := by sorry

end Werner2Copy
