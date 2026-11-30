-- Prove2me | Theorems.hex_bf.hex_81.Thm_BrickworkPorterThomas_Convergence_mass_ratio_iteration
-- name    : BrickworkPorterThomas.Convergence.mass_ratio_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:05.236747+00:00
-- url     : https://prove2.me/theorems/bf81b21e-b57f-5195-908d-6d38f1da1bee
-- title:
--   Iterated two-gate bound for the masses on nested intervals
-- statement:
--   Let $U\sim\mathcal C(l+1)$ with $l\ge 1$ on $n=2M$ qubits, let $G_*$ be the gate at position $p$ of the final layer, $x$ a fixed string, and let $S_0=S_*\subset S_1\subset\cdots$ be the nested ring intervals obtained by adding the two preceding qubits at each step, $|S_i|=2(i+1)$. Let $R_i$ be the mass of the remaining circuit $C$ on strings agreeing with $x$ outside $S_i$ (so $R_0=R$ is the mass entering $G_*$). Then
--
--   $$
--   \mathbb E\Big[\Big(\frac{R_i}{R_0}\Big)^{3/2}\Big]\le 64^{\,i}=8^{|S_i|-2}.
--   $$
--
--   This is Eq. (127) of the source: each enlargement multiplies the ratio by $P_\rho^{-1}$ for the two-gate probability of Lemma A.2, whose $-3/2$ moment is at most $(\mathbb E[B^{-3/2}])^2=64$ for $B\sim\mathrm{Beta}(2,2)$, and the tower property iterates the bound.
--
--   **Formalization Note** The ratio is taken in $[0,\infty]$, with $0/0=0$.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Eqs. (117)–(127), pp. 17–19

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem mass_ratio_iteration (M l : ℕ) (p i : Fin M) (x : Bits (2 * M)) (hM : 1 ≤ M)
    (hl : 1 ≤ l) :
    ∫⁻ g, (ENNReal.ofReal (marginalMass p (expandedInterval M l p i) x g) /
        ENNReal.ofReal (finalGateMass p x g)) ^ (3 / 2 : ℝ) ∂gateLaw M (l + 1) ≤
      64 ^ (i : ℕ) := by sorry

end BrickworkPorterThomas.Convergence
