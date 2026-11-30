-- Prove2me | Theorems.hex_75.hex_42.Thm_OAI_ThresholdParallelRepetition_MixedExposure_EventSystem_rawB_norm
-- name    : OAI.ThresholdParallelRepetition.MixedExposure.EventSystem.rawB_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:18:42.598116+00:00
-- url     : https://prove2.me/theorems/7542ce17-faac-498c-90db-39a7a809e7a8
-- title:
--   Squared norm of Bob's raw exposure state is a conditional coordinate density
-- statement:
--   Let $X$, $Y$, $I$, $R$ be finite sets, with $X$, $Y$ and $R$ nonempty, and let $m$, $n$ be finite index sets. A *profile* is a family $z=(z_i)_{i\in I}$ of question pairs $z_i=(x_i,y_i)\in X\times Y$, and for $i\in I$ and $q\in X\times Y$ we write $z^{i\leftarrow q}$ for the profile obtained from $z$ by replacing $z_i$ with $q$. A function of profiles *ignores* $x_i$ (resp. $y_i$) if its value does not change when only Alice's question $x_i$ (resp. only Bob's question $y_i$) at coordinate $i$ is changed.
--
--   An *event system* consists of the following data: a probability distribution $\mu$ on $X\times Y$; points $x_0\in X$ and $y_0\in Y$; a list $l=(l_0,\dots,l_{k-1})$ of pairwise distinct coordinates in $I$; a matrix $C\in\mathbb{C}^{m\times n}$ with $\|C\|_F^2=1$, where $\|M\|_F^2=\sum_{a,b}|M_{ab}|^2$ is the squared Frobenius (Hilbert–Schmidt) norm; for each $r\in R$, functions $F_r$ and $H_r$ from profiles to complex $m\times m$ and $n\times n$ matrices with $0\le F_r(z)\le I$ and $0\le H_r(z)\le I$ in the Loewner order, such that $F_r$ ignores every $y_i$ and $H_r$ ignores every $x_i$ ($i\in I$); functions $\theta_r$ from profiles to $[0,1]$ that ignore both $x_i$ and $y_i$ for every coordinate $i$ occurring in $l$; and a number $p>0$ such that
--   $$\sum_{r\in R}\theta_r(z)\,\langle F_r(z)\otimes H_r(z)\rangle_C\le1\ \text{ for every profile }z,\qquad\sum_{r\in R}\mathbb{E}_z\,\theta_r(z)\,\langle F_r(z)\otimes H_r(z)\rangle_C=p ,$$
--   where $\mathbb{E}_z$ is the expectation over $z\sim\mu^{\otimes I}$ (independent coordinates with law $\mu$) and $\langle A\otimes B\rangle_C=\operatorname{Re}\operatorname{tr}(C^*ACB^{\mathsf T})=\operatorname{Re}\langle\psi_C,(A\otimes B)\psi_C\rangle$ with $\psi_C=\sum_{a,b}C_{ab}\,e_a\otimes e_b$.
--
--   From an event system one builds the following objects. For $x\in X$ let $\mu(\cdot\mid x)$ be the conditional law of the second component given that the first equals $x$, and for $y\in Y$ let $\mu(\cdot\mid y)$ be the conditional law of the first component given that the second equals $y$; when the conditioning value has probability $0$, these are the point masses at $y_0$ and at $x_0$, respectively. For a function $f$ of profiles with values in a real vector space and a coordinate $i\in I$, the resampling operators are
--   $$(L_if)(z)=\mathbb{E}_{x'\sim\mu(\cdot\mid y_i)}\,f(z\text{ with }x_i\text{ replaced by }x'),\qquad(R_if)(z)=\mathbb{E}_{y'\sim\mu(\cdot\mid x_i)}\,f(z\text{ with }y_i\text{ replaced by }y').$$
--   For $0\le j\le k$ define the hybrid chain
--   $$f^r_j=L_{l_j}L_{l_{j+1}}\cdots L_{l_{k-1}}F_r,\qquad h^r_j=R_{l_{j-1}}\cdots R_{l_1}R_{l_0}H_r,$$
--   in which Alice's questions at $l_j,\dots,l_{k-1}$ and Bob's questions at $l_0,\dots,l_{j-1}$ are resampled (so $f^r_k=F_r$ and $h^r_0=H_r$).
--
--   Let $J=\{0,1,\dots,k\}\times R\times(X\times Y)^I$ and consider the families $\mathcal A=(f^r_j(z))_{(j,r,z)\in J}$ of $m\times m$ matrices and $\mathcal B=(h^r_j(z))_{(j,r,z)\in J}$ of $n\times n$ matrices. Their *common purifications* are defined as follows: for $\mathcal A$, let $G$ be the positive semidefinite $(J\times m)\times(J\times m)$ matrix with blocks $G_{tu}=\int_0^\infty K_s(A_t)^*K_s(A_u)\,ds$, where $A_t$ is the member of $\mathcal A$ with index $t$ and $K_s(A)=A(A+sI)^{-1}$, and let $W_t\in\mathbb{C}^{(J\times m)\times m}$ consist of the columns of $G^{1/2}$ indexed by $\{t\}\times m$, so that $W_t^*W_t=A_t$; for a matrix $T$ put $W^{\mathcal A}(T)=W_t$ for a fixed choice of index $t$ with $A_t=T$ (a fixed arbitrary index if there is none). The construction for $\mathcal B$ is the same. Set
--   $$U^r_j(z)=W^{\mathcal A}\bigl(f^r_j(z)\bigr)\in\mathbb{C}^{(J\times m)\times m},\qquad V^r_j(z)=W^{\mathcal B}\bigl(h^r_j(z)\bigr)\in\mathbb{C}^{(J\times n)\times n}.$$
--   For a coordinate $i$, a pair $q\in X\times Y$ and two of these purification maps $U=U_a$, $V=V_b$, the *block state* is the block-diagonal matrix
--   $$\mathcal S_i(U,V;q)=\bigoplus_{(r,z)\in R\times(X\times Y)^I}\sqrt{\frac{\mu^{\otimes I}(z)\,\theta_r(z)}{p}}\;U^r(z^{i\leftarrow q})\,C\,V^r(z^{i\leftarrow q})^{\mathsf T},$$
--   where $\mu^{\otimes I}(z)=\prod_{i'\in I}\mu(z_{i'})$; its rows are indexed by $(J\times m)\times(R\times(X\times Y)^I)$ and its columns by $(J\times n)\times(R\times(X\times Y)^I)$.
--
--   For $0\le j<k$ and $y\in Y$, *Bob's raw state* is
--   $$\mathrm{raw}^B_j(y)=\mathcal S_{l_j}\bigl(U_j,V_j;(x_0,y)\bigr).$$
--   Finally, the *event density* and its *coordinate densities* are
--   $$\rho(z)=\frac1p\sum_{r\in R}\theta_r(z)\,\langle F_r(z)\otimes H_r(z)\rangle_C,\qquad g_i(q)=\mathbb{E}_z\,\rho(z^{i\leftarrow q})\quad(i\in I,\ q\in X\times Y).$$
--
--   For every $j\in\{0,\dots,k-1\}$ and every $y\in Y$,
--
--   $$
--   \bigl\|\mathrm{raw}^B_j(y)\bigr\|_F^2=\mathbb{E}_{x\sim\mu(\cdot\mid y)}\,g_{l_j}(x,y).
--   $$
--
--   Since $\mathbb{E}_z\rho(z)=1$, the function $\rho$ is the density of the conditioned law $\nu=\rho\,\mu^{\otimes I}$, $g_i$ is the density, relative to $\mu$, of the question pair at coordinate $i$ under $\nu$, and for $y$ of positive probability the right-hand side is the density of Bob's question at coordinate $l_j$ relative to the second marginal of $\mu$. The state $\mathrm{raw}^B_j(y)$ depends only on Bob's question $y$ at the fresh coordinate (the pinned value $x_0$ is immaterial, since $U_j$ and $V_j$ ignore Alice's question at $l_j$). The identity is used to bound the cost of normalizing it to a unit state: by the formula $\|C-C/\|C\|_F\|_F^2=(\|C\|_F-1)^2$ this cost becomes a Hellinger-type quantity controlled by relative entropy. It is the mirror image of the corresponding identity for Alice's raw state.
--
--   **Formalization Note** `S : EventSystem X Y I R m n` bundles the data above. `S.rawB j y` is `stateAt` at coordinate `S.l[j]` with the purification maps `S.U j`, `S.V j` (built by `commonMap` from `chainLeftFamily` and `chainRightFamily`) and the pinned pair `(S.x₀, y)`. `coordDensity (fun _ => S.μ) S.density i q` is $g_i(q)$, `S.μ.givenSecond S.x₀ y` is $\mu(\cdot\mid y)$, and `hsSq` is $\|\cdot\|_F^2$. The index $j$ ranges over `Fin S.l.length`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/EntangledGames/ExposureData.lean#L124-L136

import Mathlib
import Definitions.hex_37.hex_a8.Def_EntangledGames
import Definitions.hex_18.hex_f6.Def_OAI_Probability_EntangledGames_Basic
import Definitions.hex_f2.hex_91.Def_OAI_Probability_EntangledGames_Resolvent
import Definitions.hex_bc.hex_d7.Def_OAI_Probability_EntangledGames_SpectralEntropy
import Definitions.hex_b2.hex_14.Def_OAI_Probability_EntangledGames_Purification
import Definitions.hex_31.hex_ad.Def_OAI_Probability_EntangledGames_MeasurementTransport
import Definitions.hex_7e.hex_8d.Def_OAI_Probability_EntangledGames_HilbertSchmidt
import Definitions.hex_d3.hex_de.Def_OAI_Probability_EntangledGames_SpectralBins
import Definitions.hex_41.hex_0b.Def_OAI_Probability_EntangledGames_CoherentFilters
import Definitions.hex_74.hex_ac.Def_OAI_Probability_EntangledGames_SamplingStrategy
import Definitions.hex_9e.hex_35.Def_OAI_Probability_EntangledGames_CorrelatedSampling
import Definitions.hex_47.hex_b9.Def_OAI_Probability_EntangledGames_FiniteProbability
import Definitions.hex_da.hex_9c.Def_OAI_Probability_EntangledGames_RelativeEntropy
import Definitions.hex_79.hex_66.Def_OAI_Probability_EntangledGames_Resampling
import Definitions.hex_03.hex_2e.Def_OAI_Probability_EntangledGames_EffectExposure
import Definitions.hex_dc.hex_f5.Def_OAI_Probability_EntangledGames_ExposureChain
import Definitions.hex_7f.hex_15.Def_OAI_Probability_EntangledGames_BlockStates
import Definitions.hex_a2.hex_b5.Def_OAI_Probability_EntangledGames_FreshStates
import Definitions.hex_76.hex_17.Def_OAI_Probability_EntangledGames_ExposureData

open OAI OAI.ThresholdParallelRepetition OAI.ThresholdParallelRepetition.MixedExposure OAI.ThresholdParallelRepetition.MixedExposure.EventSystem
universe u_X u_Y u_I u_R u_m u_n
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix
open QuantumSampling Resolvent OperatorEntropy FiniteProbability Law
variable (X : Type u_X) (Y : Type u_Y) (I : Type u_I) (R : Type u_R) (m : Type u_m) (n : Type u_n) [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {X Y I R m n} [Nonempty X] [Nonempty Y] [Nonempty R]
variable (S : EventSystem X Y I R m n)

theorem OAI.ThresholdParallelRepetition.MixedExposure.EventSystem.rawB_norm (j : Fin S.l.length) (y : Y) : hsSq (S.rawB j y) =
    (S.μ.givenSecond S.x₀ y).avg (fun x => coordDensity (fun _ : I => S.μ) S.density S.l[j.val] (x,y)) := by sorry
