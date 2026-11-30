-- Prove2me | Theorems.hex_77.hex_ef.Thm_Auto_increaseDataBracketDomination
-- name    : Auto.increaseDataBracketDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:36.866951+00:00
-- url     : https://prove2.me/theorems/77ef129c-73d0-5f57-87ce-59f85a63a6dc
-- title:
--   Auto: increase Data Bracket Domination
-- statement:
--   **Proposition (bracket domination - reduction variant).**
--
--   Let $a\in A$, and let
--   $
--   \mathcal P\subset B_{\operatorname{dist}}(a,1)^2\times[2)$ be such that $\#\mathcal P\leq5$. Assume
--   additionally that
--
--   $$
--       t_0(j)\leq a(j),
--       \quad
--       t_1(j)\leq a(j)
--   $$
--
--   for every $(t_0,t_1,u)\in\mathcal P$ and $j\in\mathbb Z$.
--   Suppose that $M_j\in W_0(\mathbb R^2)$ satisfies
--
--   $$
--   \widehat M_j(\xi,-\xi)=0
--   $$
--
--   and
--
--   $$
--   |M_j(v)|
--   \leq
--   \sum_{(t_0,t_1,u)\in\mathcal P}
--   \langle(W_uv)_0\rangle_{(t_0(j))}^{3/2}
--   \langle(W_uv)_1\rangle_{(t_1(j))}^{3/2}.
--   $$
--
--   Let $\lambda_{h,j}^-,\lambda_{h,j}^+$ be as in Lemma `Auto.rhoKernelsReduction`.
--   For $h\in\mathbb{N}$, $j\in \mathbb{Z}$, we define
--   $
--   \sigma_{h,j} = s(2^{h} a,j)
--   $
--   and
--
--   $$
--   N_{h,j} =
--   \mathcal F^{-1}\left((\xi,\eta) \mapsto
--   (\widehat{\Phi_{(\lambda_{h,j}^-)}}-\widehat{\Phi_{(\lambda_{h,j}^+)}})(\xi+\eta)
--   \widehat{\sigma_{h,j}}(\xi+\eta)^{-\nu} \widehat{M_j}(\xi,\eta)\right),
--   $$
--
--   Then for every $h\in\mathbb N$, there exist a finite set
--   $\mathcal B_h$, numbers $u_{h,b}\in[2)$, and pairs
--
--   $$
--   \beta_{h,b}
--   =
--   (\beta_{h,b}^0,\beta_{h,b}^1)\in A^2,
--   \qquad b\in\mathcal B_h,
--   $$
--
--   satisfying
--
--   $$
--       \#\mathcal B_h
--       \leq
--       C_{\text{bracket domination - reduction variant},0},
--   $$
--
--   $$
--       \operatorname{dist}(a,\beta_{h,b}^\ell)
--       \leq
--        (1+h)
--   $$
--
--   for every $b\in\mathcal B_h$ and $\ell\in[2)$, and
--
--   $$
--   |N_{h,j}(v)| \leq C_{\text{bracket domination - reduction variant},1} 2^{-h/3} \sum_{b\in\mathcal
--       B_h} \langle(W_{u_{h,b}}v)_0 \rangle_{(\beta_{h,b}^0(j))}^{7/6} \langle(W_{u_{h,b}}v)_1
--       \rangle_{(\beta_{h,b}^1(j))}^{7/6}
--   $$
--
--   where $C_{\text{bracket domination - reduction variant},0}=2^6$, $C_{\text{bracket domination -
--   reduction variant},1}
--   =
--   2^{10}C_{\rho\text{ kernels - reduction variant}}$.
--   In particular,
--
--   $$
--       \Delta(\beta_{h,b})
--       \leq
--       2(1+h).
--   $$
--
--   See also `Auto.increaseDataBracketDomination`,
--   `Auto.rhoKernelsReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5063-L5072
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5063-L5072

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.increaseDataBracketDomination {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) :
    Nonempty (aux_ReductionBracketDominationWitness (n := n) D h) := by sorry
