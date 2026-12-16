-- Prove2me | Theorems.hex_ba.hex_a4.Thm_Werner2Copy_lemma_3_2
-- name    : Werner2Copy.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:30.803118+00:00
-- url     : https://prove2.me/theorems/baa443c0-4bf3-51e3-a839-2e6f1055a651
-- title:
--   Lemma 3.2 — projection kernel $\langle\mathcal Q_V,\mathcal Q_{V'}\rangle_{HS}$ (14) and $\|\mathcal Q_V\|_{HS}^2=(3-h_V)/2$ (15)
-- statement:
--   For any $V,V'\in\mathcal K$,
--
--   $$
--   \langle\mathcal Q_V,\mathcal Q_{V'}\rangle_{HS}=\tfrac14\Big((\mathrm{Tr}(U_V^*U_{V'}))^2+\mathrm{Tr}\big((U_V^*U_{V'})^2\big)-\langle S_{V'}V,S_VV'\rangle_{\mathcal K}\Big).\tag{14}
--   $$
--
--   In particular, if $V_1,V_2$ are Hilbert–Schmidt orthonormal, then $\|\mathcal Q_V\|_{HS}^2=(3-h_V)/2$. (15)
--
--   Differences from the source:
--   - encoding: $Q_V$, $DQ_V[W]$ as operators on $\mathbb C^2\vee\mathbb C^2$ and $\langle A,B\rangle_{HS}=\mathrm{Tr}(A^*B)$ on that subspace → maps on all of $\mathbb C^2\otimes\mathbb C^2$, with $\langle A,B\rangle_{HS}=\sum_\xi\langle A\xi,B\xi\rangle$ over the orthonormal basis $\xi_{11},\xi_{12},\xi_{22}$ of $\mathbb C^2\vee\mathbb C^2$ (`hsInnerSym`, `hsNormSqSym`); reason: the HS inner product of the restrictions is basis independent; this is the basis of the paper's proof (p. 10), so only values on $\mathbb C^2\vee\mathbb C^2$ enter
--   - encoding: $h_V=\tfrac12\langle V,S_V^*S_VV\rangle\in\mathbb C$ → `hV V` $=\tfrac12\,\mathrm{Re}\langle V,S_V^*S_VV\rangle_K\in\mathbb R$; reason: the value equals $\tfrac12\|S_VV\|_K^2$, which is real, so taking the real part changes nothing
--   - encoding: pairs $V=(V_1,V_2)$ indexed by $1,2$ → `KSp d = Fin 2 → Matrix (Fin d) (Fin d) ℂ`, indices $0,1$; $S_V^*$ written explicitly as $Z\mapsto(V_iZ_1+Z_2V_i)_i$; reason: re-indexing; the explicit formula is the adjoint of $S_V$ for $\langle\cdot,\cdot\rangle_K$
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Lemma 3.2, p. 10

import Mathlib
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
import Definitions.hex_60.hex_b4.Def_Werner2Copy_K
import Definitions.hex_58.hex_48.Def_Werner2Copy_QV

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Lemma 3.2** (projection kernel and zeroth-order identity), arXiv:2607.21367v3, p. 10.
For any `V, V′ ∈ K`,
`⟨Q_V, Q_{V′}⟩_HS = ¼((Tr(U_V* U_{V′}))² + Tr((U_V* U_{V′})²) − ⟨S_{V′} V, S_V V′⟩_K)` (Eq. (14));
if `V1, V2` are Hilbert–Schmidt orthonormal, `‖Q_V‖_HS² = (3 − h_V)/2` (Eq. (15)). -/
theorem lemma_3_2 (d : ℕ) :
    (∀ V V' : KSp d, hsInnerSym (QV V) (QV V') =
      (1 / 4 : ℂ) * ((trace ((UV V)ᴴ * UV V')) ^ 2 + trace (((UV V)ᴴ * UV V') ^ 2) -
        innerK (SOp V' V) (SOp V V'))) ∧
    (∀ V : KSp d, IsHSOrthonormal V → hsNormSqSym (QV V) = (3 - hV V) / 2) := by sorry

end Werner2Copy
