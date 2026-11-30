-- Prove2me | Theorems.hex_64.hex_f6.Thm_LanglandsTunnell_RankinSelberg_exists_rsLocalIntegral_clearedFE_datum_of_centralChar_eq_of_deepTwist_pairStability32_of_bump
-- name    : LanglandsTunnell.RankinSelberg.exists_rsLocalIntegral_clearedFE_datum_of_centralChar_eq_of_deepTwist_pairStability32_of_bump
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:07.680094+00:00
-- url     : https://prove2.me/theorems/64f60299-0159-5ac0-8e3d-6f05212127f9
-- title:
--   Non-degenerate local datum realising pair 2's cleared functional equation
-- statement:
--   Throughout, $p$ is a height-one prime of $\mathcal O_{\mathbb Q}$, $\mathbb Q_p :=$ `p.adicCompletion ℚ` its completion, $q :=$ `Ideal.absNorm p.asIdeal`, and $\psi_p :=$ [`NumberField.StandardAddChar.psiLocal ℚ p`](def/LanglandsTunnell_StandardLocalConstantsAt.html#L65) the standard local additive character. For $g$ in $\mathrm{GL}_n(\mathbb Q_p)$, $|{\det g}|$ denotes `modulus` of $\det g$, i.e. the value of the distributive Haar character at $\det g$. The group $\mathrm{GL}_2(\mathbb Q_p)$ is equipped with its Borel $\sigma$-algebra.
--
--   The character data: four homomorphisms $\omega_3,\chi,\xi,\theta_0 : \mathbb Q_p^\times \to \mathbb C^\times$, each assumed unitary (`hω₃u`, `hχu`, `hξu`, `hθu`: all values have absolute value $1$); natural numbers $k_p$ and $B$ with `HasConductorExponentAt ℚ p χ kp` and `HasConductorExponentAt ℚ p ξ B`, that is, $\chi$ (resp. $\xi$) is trivial on the higher unit set `higherUnitsAt ℚ p kp` (resp. at level $B$) — the units $u$ with $v(u)=1$ and, when the level $n$ is positive, $v(u-1)\le q^{-n}$ — and is non-trivial on `higherUnitsAt ℚ p m` for every $m$ below that level; and a natural number $f$.
--
--   The $\mathrm{GL}_3$ data: two functions $W_1,W_2 : \mathrm{GL}_3(\mathbb Q_p)\to\mathbb C$, each satisfying `IsGL3PsiWhittakerFn` for $\psi_p^{-1}$, i.e. $W_i(u(x,y,z)g)=\psi_p(x+y)^{-1}W_i(g)$ for all $x,y,z$ and all $g$, where $u(x,y,z)$ is the upper unipotent matrix with entries $x,y,z$ (`hW1law`, `hW2law`); each right invariant under some open subgroup of $\mathrm{GL}_3(\mathbb Q_p)$ (`hW1sm`, `hW2sm`); and each transforming under the centre by $\omega_3$: $W_i(t\cdot 1_3\, h)=\omega_3(t)W_i(h)$ (`hω1`, `hω2`). Natural numbers $d_1,d_2$ are given together with `hlev1` and `hlev2`: for $i=1,2$ there is a non-zero $W'$ in `gl3CyclicSubspace` $W_i$ (the $\mathbb C$-span of the right translates $g\mapsto W_i(gh)$) such that for every $k$ in `localMaximalCompact3` (all entries of $k$ and of $k^{-1}$ of valuation $\le 1$) whose entries satisfy $v(k_{ij}-\delta_{ij})\le q^{-d_i}$, the function $g\mapsto \chi(\det g)^{-1}W'(g)$ is invariant under right translation by $k$.
--
--   The $\mathrm{GL}_2$ data: a natural number $b$ with $\theta_0$ trivial on `higherUnitsAt ℚ p b` (`hcθ`); a non-zero ideal $N$ of $\mathcal O_{\mathbb Q}$ with $p^b\mid N$ and $p^{b+1}\nmid N$ (`hN`, `hNb`); and a function $w_{2,\mathrm{base}} : \mathrm{GL}_2(\mathbb Q_p)\to\mathbb C$ subject to: `hw₂law`, $w_{2,\mathrm{base}}(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\,g)=\psi_p(x)\,w_{2,\mathrm{base}}(g)$; `hw₂K`, right invariance under [`AdelicDock.localLevelOne (𝓞 ℚ) ℚ p N`](def/AdelicDock_LocalEmbedding.html#L178), the pullback along the local embedding of the finite-adelic level-one subgroup of $N$; `hw₂ne`, $w_{2,\mathrm{base}}\neq 0$; `hw₂irr`, writing $V$ for the span of the right translates of $w_{2,\mathrm{base}}$, every non-zero $w\in V$ has $w_{2,\mathrm{base}}$ in the span of the right translates of $w$; `hw₂adm`, for every open subgroup $U$ there is a finite set $B$ of functions such that every $U$-right-invariant $w\in V$ lies in the span of $B$; and `hcentral`, $w_{2,\mathrm{base}}(z\cdot 1_2\, g)=\theta_0(z)\,w_{2,\mathrm{base}}(g)$. Finally $w_{0,p}\in\mathrm{GL}_2(\mathbb Q_p)$ is the element with matrix $\begin{pmatrix}0&1\\1&0\end{pmatrix}$.
--
--   The numerical hypotheses are $2\max(d_1,d_2)+2\le B$, $B<k_p$, $f\le k_p$, $f+2\max(d_1,d_2)+3\le 2k_p$ and $2b+1\le k_p$.
--
--   The bump hypotheses `hbump1` and `hbump2` assert, for $i=1,2$, the existence of $W_0$ in `gl3CyclicSubspace` of the twisted function $g\mapsto \xi(\det g)\chi(\det g)^{-1}W_i(g)$ with four properties: $W_0$ is invariant under right translation by every element of `congruenceK1 (𝓞 ℚ) ℚ p f` (the $k$ in `localMaximalCompact3` with $v(k_{20}),v(k_{21})\le q^{-f}$ and $v(k_{22}-1)\le q^{-f}$); $W_0\circ\iota$ is right invariant under [`AdelicDock.localLevelOne (𝓞 ℚ) ℚ p ⊤`](def/AdelicDock_LocalEmbedding.html#L178), where $\iota =$ `iotaGL` is the embedding $\mathrm{GL}_2\hookrightarrow\mathrm{GL}_3$ by $h\mapsto \mathrm{diag}(h,1)$; the support condition that $W_0(\iota h)\neq0$ forces $h=\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\,k$ for some $x\in\mathbb Q_p$ and some $k$ in that level-one subgroup; and the normalisation $W_0(\iota 1)=1$.
--
--   The rationality hypotheses `hrat1` and `hrat2` assert, for $i=1,2$: for every Haar measure $\mu_2$ on $\mathrm{GL}_2(\mathbb Q_p)$ and every Haar measure $\mu_{N_2}$ on the range $\mathcal N$ of `unipotentGL2Hom`, for every $w_2\in V$ and every $W_3$ in `gl3CyclicSubspace` $W_i$, there are polynomials $P,P_d,Q,Q_d\in\mathbb C[X]$, integers $m,m_d$ and reals $\sigma_2,\sigma_3$ with $Q\neq0$, $Q_d\neq0$ such that: for $\operatorname{Re}s>\sigma_2$ the function $g\mapsto W_3(\iota g)\,w_2(g)\,|{\det g}|^{s-1/2}$ is integrable for $\mu_2$ weighted by [`HaarQuotient.density`](def/HaarQuotient.html#L25) $\mathcal N\ \mu_{N_2}$; for $\operatorname{Re}s>\sigma_3$ the corresponding dual integrand $g\mapsto (\mathrm{dualWhittakerFn3}\,W_3)(\iota g)\cdot|{\det g}|\,w_2(w_{0,p}\,{}^t\!g^{-1})\,|{\det g}|^{s-1/2}$ is integrable for the same measure, where `dualWhittakerFn3` $W_3$ is $g\mapsto W_3(\mathrm{w}_3\,{}^t\!g^{-1})$ with $\mathrm w_3$ the long Weyl element of $\mathrm{GL}_3$ and `transposeInvN (Fin 2)` is $g\mapsto {}^t\!g^{-1}$; and the two rationality identities, valid for $\operatorname{Re}s>\sigma_2$ respectively $\operatorname{Re}s>\sigma_3$,
--   $$\mathrm{rsLocalIntegral}(s; W_3\circ\iota, w_2)\cdot Q(q^{-s}) = q^{ms}P(q^{-s}),\qquad \mathrm{rsLocalIntegral}(s; (\mathrm{dualWhittakerFn3}\,W_3)\circ\iota, |{\det\cdot}|\,w_2(w_{0,p}\,{}^t(\cdot)^{-1}))\cdot Q_d(q^{-s}) = q^{m_ds}P_d(q^{-s}),$$
--   where [`RSCarrier.rsLocalIntegral`](def/LanglandsTunnell_RSCarrier.html#L16) with data $\mu_2$, $\mathcal N$, $\mu_{N_2}$ and $\delta=|{\det\cdot}|$ is by definition the integral of $(W g)(F g)\,\delta(g)^{s-1/2}$ against $\mu_2$ weighted by that density.
--
--   The hypothesis `hΓ₁` asserts the existence of polynomials $R_1',R_2'$ and an integer $r'$ with $R_2'\neq0$ such that, for all Haar measures $\mu_2,\mu_{N_2}$ as above, all $w_2\in V$, all $W_3$ in `gl3CyclicSubspace` $W_1$ and every datum $(P,P_d,Q,Q_d,m,m_d,\sigma_2,\sigma_3)$ with $Q\neq0$, $Q_d\neq0$ satisfying the two integrability clauses and the two rationality identities just described, the cleared functional equation
--   $$R_2'(q^{s})\,\bigl(q^{m_ds}P_d(q^{-s})\bigr)\,Q(q^{s}) = \bigl(R_1'(q^{s})\,q^{r's}\bigr)\,\bigl(q^{-ms}P(q^{s})\bigr)\,Q_d(q^{-s})$$
--   holds for all $s\in\mathbb C$. Independently, polynomials $R_1,R_2$ and an integer $r$ are given with $R_2\neq0$ (`hR₂`) together with `hFE₂`, which is the same implication with these fixed $R_1,R_2,r$ but with $W_3$ ranging over `gl3CyclicSubspace` $W_2$ instead.
--
--   Conclusion. For every Haar measure $\mu_2$ on $\mathrm{GL}_2(\mathbb Q_p)$ and every Haar measure $\mu_{N_2}$ on $\mathcal N$ there exist $w_2\in V$, $W_3$ in `gl3CyclicSubspace` $W_1$, polynomials $P,P_d,Q,Q_d$, integers $m,m_d$ and reals $\sigma_2,\sigma_3$ such that $Q\neq0$, $Q_d\neq0$ and $P\neq0$; the integrand $g\mapsto W_3(\iota g)w_2(g)|{\det g}|^{s-1/2}$ is integrable for the weighted measure whenever $\operatorname{Re}s>\sigma_2$, and the dual integrand $g\mapsto (\mathrm{dualWhittakerFn3}\,W_3)(\iota g)\cdot|{\det g}|\,w_2(w_{0,p}\,{}^t\!g^{-1})\cdot|{\det g}|^{s-1/2}$ is integrable whenever $\operatorname{Re}s>\sigma_3$; the two rationality identities $\mathrm{rsLocalIntegral}(s;W_3\circ\iota,w_2)\,Q(q^{-s}) = q^{ms}P(q^{-s})$ for $\operatorname{Re}s>\sigma_2$ and $\mathrm{rsLocalIntegral}(s;(\mathrm{dualWhittakerFn3}\,W_3)\circ\iota, |{\det\cdot}|\,w_2(w_{0,p}\,{}^t(\cdot)^{-1}))\,Q_d(q^{-s}) = q^{m_ds}P_d(q^{-s})$ for $\operatorname{Re}s>\sigma_3$ hold; and, for every $s\in\mathbb C$, the cleared functional equation with the given $(R_1,R_2,r)$ of `hFE₂`:
--   $$R_2(q^{s})\,\bigl(q^{m_ds}P_d(q^{-s})\bigr)\,Q(q^{s}) = \bigl(R_1(q^{s})\,q^{rs}\bigr)\,\bigl(q^{-ms}P(q^{s})\bigr)\,Q_d(q^{-s}).$$
--   Thus the conclusion produces a single non-degenerate datum for the first $\mathrm{GL}_3$ function $W_1$ paired with $V$ which nevertheless satisfies the functional equation governed by the $\gamma$-datum of the second pair.
--
--   This is the witness step in the pair-stability comparison underlying the Jacquet–Shalika treatment of highly ramified $\varepsilon$-factors for $\mathrm{GL}_3\times\mathrm{GL}_2$: it exhibits, for each choice of Haar measures, one test vector pair whose Rankin–Selberg local integrals have a non-degenerate rational form ($P\neq0$) and already obey the cleared functional equation attached to the second pair. It is used by [`LanglandsTunnell.RankinSelberg.forall_rsLocalIntegral_clearedFE_of_forall_rsLocalIntegral_clearedFE_of_centralChar_eq_of_deepTwist_pairStability32_of_bump`](thm.html#LanglandsTunnell.RankinSelberg.forall_rsLocalIntegral_clearedFE_of_forall_rsLocalIntegral_clearedFE_of_centralChar_eq_of_deepTwist_pairStability32_of_bump), where combination with uniqueness and transfer statements for rational forms upgrades the single witness to all data, en route to the converse-theorem input of the Langlands–Tunnell argument.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_RankinSelberg_exists_rsLocalIntegral_clearedFE_datum_of_centralChar_eq_of_deepTwist_pairStability32_of_bump.lean

import Definitions.hex_da.hex_86.Def_LanglandsTunnell_CubicInduction_CellBumps
import Definitions.hex_29.hex_b7.Def_LanglandsTunnell_CubicInduction_MirabolicMajorant
import Definitions.hex_13.hex_aa.Def_UnramifiedWhittaker_HeckeRecursion
import Definitions.hex_95.hex_c5.Def_AutomorphicForm_LocalOrbitalBase
import Definitions.hex_7a.hex_1d.Def_LanglandsTunnell_CubicInduction_LocalZeta31
import Definitions.hex_33.hex_c0.Def_LanglandsTunnell_RSCarrier
import Definitions.hex_fc.hex_3a.Def_LanglandsTunnell_StandardLocalConstantsAt
import Definitions.hex_d8.hex_95.Def_LanglandsTunnell_CubicLambda
import Definitions.hex_5a.hex_93.Def_M4aHerbrand_GenuineDescent
import Definitions.hex_15.hex_29.Def_DedekindDomain_Completion_BaseChange
import Definitions.hex_5b.hex_eb.Def_AutomorphicForm_SmoothingKernel
import Definitions.hex_f5.hex_72.Def_LanglandsTunnell_LambdaSquared
import Definitions.hex_7a.hex_44.Def_LanglandsTunnell_CubicInduction_ArchZeta31
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_ef.hex_5e.Def_RatIdele_Normalizer
import Definitions.hex_c1.hex_c3.Def_LanglandsTunnell_CubicInduction_Structure
import Definitions.hex_b6.hex_9c.Def_LanglandsTunnell_CubicInduction_GlobalZeta31
import Definitions.hex_1c.hex_9c.Def_AdelicDock_LocalEmbedding
import Definitions.hex_26.hex_12.Def_NumberField_StandardGlobalAddCharRat
import Definitions.hex_60.hex_70.Def_LanglandsTunnell_RankinSelbergEuler
import Definitions.hex_bc.hex_83.Def_LanglandsTunnell_CubicInduction_PrincipalSeries2
import Definitions.hex_39.hex_12.Def_LanglandsTunnell_CubicInduction_Congruence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open IsDedekindDomain NumberField AutomorphicForm LanglandsTunnell.RankinSelberg MeasureTheory
  LanglandsTunnell.TateLocal NumberField.TateGlobal UnramifiedWhittaker
  LanglandsTunnell.Converse LanglandsTunnell.CubicInduction
open scoped nonZeroDivisors

open scoped Classical in

open scoped Classical in

theorem LanglandsTunnell.RankinSelberg.exists_rsLocalIntegral_clearedFE_datum_of_centralChar_eq_of_deepTwist_pairStability32_of_bump
    (p : HeightOneSpectrum (𝓞 ℚ))

    (ω₃ : (p.adicCompletion ℚ)ˣ →* ℂˣ) (hω₃u : ∀ x : (p.adicCompletion ℚ)ˣ, ‖((ω₃ x : ℂˣ) : ℂ)‖ = 1)
    (χ : (p.adicCompletion ℚ)ˣ →* ℂˣ) (hχu : ∀ x : (p.adicCompletion ℚ)ˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1)
    (kp : ℕ) (hkp : LanglandsTunnell.TateLocal.HasConductorExponentAt ℚ p χ kp)

    (ξ : (p.adicCompletion ℚ)ˣ →* ℂˣ) (hξu : ∀ x : (p.adicCompletion ℚ)ˣ, ‖((ξ x : ℂˣ) : ℂ)‖ = 1)
    (B : ℕ) (hξB : LanglandsTunnell.TateLocal.HasConductorExponentAt ℚ p ξ B) (f : ℕ)

    (W1 : LocalGL3 p → ℂ)
    (hW1law : IsGL3PsiWhittakerFn (NumberField.StandardAddChar.psiLocal ℚ p)⁻¹ W1)
    (hW1sm : ∃ Uv : Subgroup (LocalGL3 p), IsOpen (Uv : Set (LocalGL3 p)) ∧
      ∀ k ∈ Uv, ∀ g : LocalGL3 p, W1 (g * k) = W1 g)
    (hω1 : ∀ (t : (p.adicCompletion ℚ)ˣ) (h : LocalGL3 p),
      W1 (Matrix.GeneralLinearGroup.scalar (Fin 3) t * h) = ((ω₃ t : ℂˣ) : ℂ) * W1 h)

    (d₁ : ℕ)
    (hlev1 : ∃ W' ∈ gl3CyclicSubspace W1, W' ≠ 0 ∧
      ∀ k ∈ localMaximalCompact3 (𝓞 ℚ) ℚ p,
        (∀ i j : Fin 3, Valued.v ((k : Matrix (Fin 3) (Fin 3) (p.adicCompletion ℚ)) i j -
            (1 : Matrix (Fin 3) (Fin 3) (p.adicCompletion ℚ)) i j) ≤ WithZero.exp (-(d₁ : ℤ))) →
        ∀ g : LocalGL3 p,
          ((χ (Matrix.GeneralLinearGroup.det (g * k)) : ℂˣ) : ℂ)⁻¹ * W' (g * k) =
            ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ * W' g)

    (W2 : LocalGL3 p → ℂ)
    (hW2law : IsGL3PsiWhittakerFn (NumberField.StandardAddChar.psiLocal ℚ p)⁻¹ W2)
    (hW2sm : ∃ Uv : Subgroup (LocalGL3 p), IsOpen (Uv : Set (LocalGL3 p)) ∧
      ∀ k ∈ Uv, ∀ g : LocalGL3 p, W2 (g * k) = W2 g)
    (hω2 : ∀ (t : (p.adicCompletion ℚ)ˣ) (h : LocalGL3 p),
      W2 (Matrix.GeneralLinearGroup.scalar (Fin 3) t * h) = ((ω₃ t : ℂˣ) : ℂ) * W2 h)

    (d₂ : ℕ)
    (hlev2 : ∃ W' ∈ gl3CyclicSubspace W2, W' ≠ 0 ∧
      ∀ k ∈ localMaximalCompact3 (𝓞 ℚ) ℚ p,
        (∀ i j : Fin 3, Valued.v ((k : Matrix (Fin 3) (Fin 3) (p.adicCompletion ℚ)) i j -
            (1 : Matrix (Fin 3) (Fin 3) (p.adicCompletion ℚ)) i j) ≤ WithZero.exp (-(d₂ : ℤ))) →
        ∀ g : LocalGL3 p,
          ((χ (Matrix.GeneralLinearGroup.det (g * k)) : ℂˣ) : ℂ)⁻¹ * W' (g * k) =
            ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ * W' g)

    (θ₀ : (p.adicCompletion ℚ)ˣ →* ℂˣ) (hθu : ∀ z : (p.adicCompletion ℚ)ˣ, ‖((θ₀ z : ℂˣ) : ℂ)‖ = 1)
    (b : ℕ) (hcθ : ∀ u ∈ LanglandsTunnell.TateLocal.higherUnitsAt ℚ p b, θ₀ u = 1)
    (N : Ideal (𝓞 ℚ)) (hN : N ≠ ⊥) (hNb : p.asIdeal ^ b ∣ N ∧ ¬ p.asIdeal ^ (b + 1) ∣ N)
    (w₂base : GL (Fin 2) (p.adicCompletion ℚ) → ℂ)
    (hw₂law : ∀ (x : p.adicCompletion ℚ) (g : GL (Fin 2) (p.adicCompletion ℚ)),
      w₂base (unipotent x * g) = NumberField.StandardAddChar.psiLocal ℚ p x * w₂base g)
    (hw₂K : ∀ k ∈ AdelicDock.localLevelOne (𝓞 ℚ) ℚ p N, ∀ g : GL (Fin 2) (p.adicCompletion ℚ), w₂base (g * k) = w₂base g)
    (hw₂ne : w₂base ≠ 0)
    (hw₂irr : ∀ w ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
      w ≠ 0 → w₂base ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w (g * h)))
    (hw₂adm : ∀ U : Subgroup (GL (Fin 2) (p.adicCompletion ℚ)), IsOpen (U : Set (GL (Fin 2) (p.adicCompletion ℚ))) →
      ∃ B : Finset (GL (Fin 2) (p.adicCompletion ℚ) → ℂ),
        ∀ w ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
          (∀ k ∈ U, ∀ g : GL (Fin 2) (p.adicCompletion ℚ), w (g * k) = w g) →
            w ∈ Submodule.span ℂ (B : Set (GL (Fin 2) (p.adicCompletion ℚ) → ℂ)))
    (hcentral : ∀ (z : (p.adicCompletion ℚ)ˣ) (g : GL (Fin 2) (p.adicCompletion ℚ)),
      w₂base (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((θ₀ z : ℂˣ) : ℂ) * w₂base g)
    (w₀p : GL (Fin 2) (p.adicCompletion ℚ)) (hw₀p : (w₀p : Matrix (Fin 2) (Fin 2) (p.adicCompletion ℚ)) = !![0, 1; 1, 0])

    (hB : 2 * max d₁ d₂ + 2 ≤ B) (hBk : B < kp) (hfk : f ≤ kp) (hfk2 : f + 2 * max d₁ d₂ + 3 ≤ 2 * kp) (hbk : 2 * b + 1 ≤ kp)

    (hbump1 : ∃ W₀ ∈ gl3CyclicSubspace (fun g : LocalGL3 p =>
        ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ * W1 g),
      (∀ k ∈ congruenceK1 (𝓞 ℚ) ℚ p f, ∀ g : LocalGL3 p, W₀ (g * k) = W₀ g) ∧
      (∀ k ∈ AdelicDock.localLevelOne (𝓞 ℚ) ℚ p ⊤, ∀ h : GL (Fin 2) (p.adicCompletion ℚ), W₀ (iotaGL (h * k)) = W₀ (iotaGL h)) ∧
      (∀ h : GL (Fin 2) (p.adicCompletion ℚ), W₀ (iotaGL h) ≠ 0 →
        ∃ x : p.adicCompletion ℚ, ∃ k ∈ AdelicDock.localLevelOne (𝓞 ℚ) ℚ p ⊤, h = unipotentGL2 x * k) ∧
      W₀ (iotaGL 1) = 1)

    (hbump2 : ∃ W₀ ∈ gl3CyclicSubspace (fun g : LocalGL3 p =>
        ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ * W2 g),
      (∀ k ∈ congruenceK1 (𝓞 ℚ) ℚ p f, ∀ g : LocalGL3 p, W₀ (g * k) = W₀ g) ∧
      (∀ k ∈ AdelicDock.localLevelOne (𝓞 ℚ) ℚ p ⊤, ∀ h : GL (Fin 2) (p.adicCompletion ℚ), W₀ (iotaGL (h * k)) = W₀ (iotaGL h)) ∧
      (∀ h : GL (Fin 2) (p.adicCompletion ℚ), W₀ (iotaGL h) ≠ 0 →
        ∃ x : p.adicCompletion ℚ, ∃ k ∈ AdelicDock.localLevelOne (𝓞 ℚ) ℚ p ⊤, h = unipotentGL2 x * k) ∧
      W₀ (iotaGL 1) = 1)

    (hrat1 :
      letI := localGLBorel ℚ p
      haveI := borelSpace_localGLBorel ℚ p
      ∀ (μ₂ : Measure (GL (Fin 2) (p.adicCompletion ℚ))) [μ₂.IsHaarMeasure]
          (μN₂ : Measure ↥(unipotentGL2Hom (R := p.adicCompletion ℚ)).range) [μN₂.IsHaarMeasure],
        ∀ w₂ ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
        ∀ W₃ ∈ gl3CyclicSubspace W1,
          ∃ (P Pd Q Qd : Polynomial ℂ) (m md : ℤ) (σ₂ σ₃ : ℝ), Q ≠ 0 ∧ Qd ≠ 0 ∧

            (∀ s : ℂ, σ₂ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (W₃ (iotaGL g) * w₂ g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) ∧
            (∀ s : ℂ, σ₃ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (dualWhittakerFn3 W₃ (iotaGL g) * (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) ∧

            (∀ s : ℂ, σ₂ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => W₃ (iotaGL g)) w₂ * Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * s) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) ∧
            (∀ s : ℂ, σ₃ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => dualWhittakerFn3 W₃ (iotaGL g)) (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) * Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))))

    (hrat2 :
      letI := localGLBorel ℚ p
      haveI := borelSpace_localGLBorel ℚ p
      ∀ (μ₂ : Measure (GL (Fin 2) (p.adicCompletion ℚ))) [μ₂.IsHaarMeasure]
          (μN₂ : Measure ↥(unipotentGL2Hom (R := p.adicCompletion ℚ)).range) [μN₂.IsHaarMeasure],
        ∀ w₂ ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
        ∀ W₃ ∈ gl3CyclicSubspace W2,
          ∃ (P Pd Q Qd : Polynomial ℂ) (m md : ℤ) (σ₂ σ₃ : ℝ), Q ≠ 0 ∧ Qd ≠ 0 ∧

            (∀ s : ℂ, σ₂ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (W₃ (iotaGL g) * w₂ g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) ∧
            (∀ s : ℂ, σ₃ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (dualWhittakerFn3 W₃ (iotaGL g) * (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) ∧

            (∀ s : ℂ, σ₂ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => W₃ (iotaGL g)) w₂ * Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * s) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) ∧
            (∀ s : ℂ, σ₃ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => dualWhittakerFn3 W₃ (iotaGL g)) (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) * Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))))

    (hΓ₁ :
      letI := localGLBorel ℚ p
      haveI := borelSpace_localGLBorel ℚ p
      ∃ (R₁ R₂ : Polynomial ℂ) (r : ℤ), R₂ ≠ 0 ∧
      ∀ (μ₂ : Measure (GL (Fin 2) (p.adicCompletion ℚ))) [μ₂.IsHaarMeasure]
          (μN₂ : Measure ↥(unipotentGL2Hom (R := p.adicCompletion ℚ)).range) [μN₂.IsHaarMeasure],
        ∀ w₂ ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
        ∀ W₃ ∈ gl3CyclicSubspace W1,
          ∀ (P Pd Q Qd : Polynomial ℂ) (m md : ℤ) (σ₂ σ₃ : ℝ), Q ≠ 0 → Qd ≠ 0 →

            (∀ s : ℂ, σ₂ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (W₃ (iotaGL g) * w₂ g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) →
            (∀ s : ℂ, σ₃ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (dualWhittakerFn3 W₃ (iotaGL g) * (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) →

            (∀ s : ℂ, σ₂ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => W₃ (iotaGL g)) w₂ * Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * s) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) →
            (∀ s : ℂ, σ₃ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => dualWhittakerFn3 W₃ (iotaGL g)) (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) * Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) →

            (∀ s : ℂ,
              R₂.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) *
                  ((Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) *
                  Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) =
                (R₁.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) * (Ideal.absNorm p.asIdeal : ℂ) ^ ((r : ℂ) * s)) *
                  ((Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * (-s)) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s)) *
                  Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))))

    (R₁ R₂ : Polynomial ℂ) (r : ℤ) (hR₂ : R₂ ≠ 0)
    (hFE₂ :
      letI := localGLBorel ℚ p
      haveI := borelSpace_localGLBorel ℚ p
      ∀ (μ₂ : Measure (GL (Fin 2) (p.adicCompletion ℚ))) [μ₂.IsHaarMeasure]
          (μN₂ : Measure ↥(unipotentGL2Hom (R := p.adicCompletion ℚ)).range) [μN₂.IsHaarMeasure],
        ∀ w₂ ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
        ∀ W₃ ∈ gl3CyclicSubspace W2,
          ∀ (P Pd Q Qd : Polynomial ℂ) (m md : ℤ) (σ₂ σ₃ : ℝ), Q ≠ 0 → Qd ≠ 0 →

            (∀ s : ℂ, σ₂ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (W₃ (iotaGL g) * w₂ g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) →
            (∀ s : ℂ, σ₃ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (dualWhittakerFn3 W₃ (iotaGL g) * (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) →

            (∀ s : ℂ, σ₂ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => W₃ (iotaGL g)) w₂ * Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * s) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) →
            (∀ s : ℂ, σ₃ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => dualWhittakerFn3 W₃ (iotaGL g)) (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) * Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) →

            (∀ s : ℂ,
              R₂.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) *
                  ((Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) *
                  Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) =
                (R₁.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) * (Ideal.absNorm p.asIdeal : ℂ) ^ ((r : ℂ) * s)) *
                  ((Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * (-s)) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s)) *
                  Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))) :

    letI := localGLBorel ℚ p
    haveI := borelSpace_localGLBorel ℚ p
    ∀ (μ₂ : Measure (GL (Fin 2) (p.adicCompletion ℚ))) [μ₂.IsHaarMeasure]
          (μN₂ : Measure ↥(unipotentGL2Hom (R := p.adicCompletion ℚ)).range) [μN₂.IsHaarMeasure],
        ∃ w₂ ∈ Submodule.span ℂ (Set.range fun h : GL (Fin 2) (p.adicCompletion ℚ) => fun g : GL (Fin 2) (p.adicCompletion ℚ) => w₂base (g * h)),
        ∃ W₃ ∈ gl3CyclicSubspace W1,
          ∃ (P Pd Q Qd : Polynomial ℂ) (m md : ℤ) (σ₂ σ₃ : ℝ), Q ≠ 0 ∧ Qd ≠ 0 ∧ P ≠ 0 ∧

            (∀ s : ℂ, σ₂ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (W₃ (iotaGL g) * w₂ g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) ∧
            (∀ s : ℂ, σ₃ < s.re →
              Integrable (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                (dualWhittakerFn3 W₃ (iotaGL g) * (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) g) * ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) ^ (s - 1 / 2)) (μ₂.withDensity (HaarQuotient.density (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂))) ∧

            (∀ s : ℂ, σ₂ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => W₃ (iotaGL g)) w₂ * Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * s) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) ∧
            (∀ s : ℂ, σ₃ < s.re →
              RSCarrier.rsLocalIntegral μ₂ (unipotentGL2Hom (R := p.adicCompletion ℚ)).range μN₂
                  (fun g : GL (Fin 2) (p.adicCompletion ℚ) =>
                    (modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ))
                  s (fun g => dualWhittakerFn3 W₃ (iotaGL g)) (fun g : GL (Fin 2) (p.adicCompletion ℚ) => ((modulus ((Matrix.GeneralLinearGroup.det g : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) : ℝ) : ℂ) * w₂ (w₀p * transposeInvN (Fin 2) g)) * Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) =
                (Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) ∧

            (∀ s : ℂ,
              R₂.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) *
                  ((Ideal.absNorm p.asIdeal : ℂ) ^ ((md : ℂ) * s) * Pd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) *
                  Q.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) =
                (R₁.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s) * (Ideal.absNorm p.asIdeal : ℂ) ^ ((r : ℂ) * s)) *
                  ((Ideal.absNorm p.asIdeal : ℂ) ^ ((m : ℂ) * (-s)) * P.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ s)) *
                  Qd.eval ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) := by sorry
