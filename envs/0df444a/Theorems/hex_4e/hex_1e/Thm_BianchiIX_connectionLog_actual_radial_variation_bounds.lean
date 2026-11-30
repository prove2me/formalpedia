-- Prove2me | Theorems.hex_4e.hex_1e.Thm_BianchiIX_connectionLog_actual_radial_variation_bounds
-- name    : BianchiIX.connectionLog_actual_radial_variation_bounds
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-05T10:07:36.150687+00:00
-- url     : https://prove2.me/theorems/4e1e3a08-4e3b-4bf1-a3de-b3ae97c8732f
-- title:
--   The exact Einstein flow has the radial feedback bounds
-- statement:
--   For real variables $p,s,a,b,c$, set
--   $$K=a^2+b^2+c^2-2(ab+bc+ca),\qquad S=p^2+s^2,\qquad C=S+K.$$
--   The shear components and wall rates are
--   $$P=Kp-2a^2+b^2+c^2+ab-2bc+ac,$$
--   $$Q=Ks+\sqrt{3}(-b^2+c^2+ab-ac),$$
--   $$r_1=-S+2p,\qquad r_2=-S-p+\sqrt{3}s,\qquad r_3=-S-p-\sqrt{3}s.$$
--   These functions define the normalized vacuum Bianchi IX vector field
--   $(P,Q,r_1a,r_2b,r_3c)$.
--   For $y=(m,u,v,w)\in\mathbb R^4$, define
--   $$K(u,v,w)=u^2+v^2+w^2-2(uv+vw+wu),\qquad \kappa=u(v+w-u),$$
--   $$F_m=-v^2+w^2+u(v-w)-m\kappa,\qquad
--   F_u=\tfrac12(1-m^2-(v-w)^2+u^2)u,$$
--   $$F_v=(m-1-\kappa)v,\qquad F_w=(-m-1-\kappa)w,\qquad
--   F=(F_m,F_u,F_v,F_w),$$
--   and $E(m,v)=(m-1)^2+v^2$.
--
--   For $x=(p,s,a,b,c)$, put
--   $$\psi(p,z)=\frac{\sqrt3\,z}{1+p},\qquad
--   \Pi(x)=(\psi(p,s),\psi(p,a),\psi(p,b),\psi(p,c)).$$
--   For $y=(m,u,v,w)$, set $D(y)=3+m^2+K(u,v,w)$ and
--   $$\Xi_A(y)=\left(A-1,\frac{Am}{\sqrt3},\frac{Au}{\sqrt3},
--   \frac{Av}{\sqrt3},\frac{Aw}{\sqrt3}\right),\qquad
--   \Xi(y)=\Xi_{6/D(y)}(y).$$
--   Write $N(x)=(P,Q,r_1a,r_2b,r_3c)$ for the normalized vector field
--   and $\mathcal C(x)=C(p,s,a,b,c)$ for its constraint.
--
--   The normalized and projective state spaces are $\mathbb R^5$ and $\mathbb R^4$
--   with their finite-product norms. The maps $\Pi,\Xi,D,F$ act on these state spaces.
--
--   The projective vector field in normalized time is
--   $$G(y)=\frac6{D(y)}F(y).$$
--
--   Write $X=\mathbb R^5$, $Y=\mathbb R^4$, and let $\alpha_{x,t_0}$ be the
--   maximal solution of $\alpha'=N(\alpha)$ with initial value $x$ at $t_0$
--   and domain $I_{\max}(x,t_0)$. Put
--   $$J_{x,t_0}(t)=d_x\alpha_{x,t_0}(t),\qquad
--   \Psi_{t_0}(y,t)=\Pi(\alpha_{\Xi(y),t_0}(t)),$$
--   $$\mathcal J_{y,t_0}(t)=d\Pi_{\alpha_{\Xi(y),t_0}(t)}
--   \circ J_{\Xi(y),t_0}(t)\circ d\Xi_y.$$
--
--   Put $c=u(v+w-u)$, $s(m,u,v,w)=m-1-c$,
--   $b(m,u,v,w)=(1-m^2-(v-w)^2+u^2)/2$,
--   $D(m,u,v,w)=3+m^2+K(u,v,w)$, and $r(m,v)=\sqrt{(m-1)^2+v^2}$.
--
--   Define
--   $$\mathcal C_\mu=\{(m,u,v,w):|-m-\mu|\leq1/2,
--   \ 0\leq u\leq1/10000,\ 0\leq v,w\leq1\},$$
--   $$\omega_-(y)=s(-y_m,y_u,y_v,y_w),\qquad H(y)=F(y)/\omega_-(y).$$
--   For a normalized trajectory write
--   $$\beta(t)=\Pi(\alpha_{x,t_0}(t)),\quad A(t)=1+(\alpha_{x,t_0}(t))_0,
--   \quad I=I_{\max}(x,t_0).$$
--
--   For the positive reflected phase variable $m$, put
--   $$n(a,b)=\sqrt{a^2+b^2},\quad j(a,b)=\frac1{n(a,b)(n(a,b)+a)},$$
--   $$\phi=n(m+1,v)+n(m-1,w)-m,\quad
--   h=\frac{m+1}{n(m+1,v)}+\frac{m-1}{n(m-1,w)}-1,$$
--   $$Q=mh+\frac{v^2}{n(m+1,v)}+\frac{w^2}{n(m-1,w)},\quad
--   k=j(m+1,v)-j(m-1,w).$$
--   Write $\kappa=u(v+w-u)$, $s=m-1-\kappa$,
--   $b=(1-m^2-(v-w)^2+u^2)/2$, and
--   $$M_v=-\frac{v^2}{n(m+1,v)h},\qquad M_w=-\frac{w^2}{n(m-1,w)h}.$$
--   The four coordinate differential operators, in the order
--   $(\phi,\log u,\log v,\log w)$, are
--   $$L_0=h^{-1}\partial_m,\quad L_1=u\partial_u,\quad
--   L_2=M_v\partial_m+v\partial_v,\quad L_3=M_w\partial_m+w\partial_w.$$
--   Subscripts $i$ below denote the rational expressions obtained by these
--   rules, with total real-field division. On the regular positive-wall
--   region they are the corresponding coordinate partial derivatives. Set
--   $$N=h(v-w)+(v+w-u)Q,\quad R=h(v-w)+(v+w-u)(Q-s),$$
--   $$A=-N/s,\quad B=k/s,\quad G=uA+(vw)^2B,\quad
--   \alpha=b/s,\quad \beta=-1-2(1+\kappa)/s.$$
--   The coefficient matrix $C$ has rows $(G_i)_i$, $(\alpha_i)_i$ and
--   $(\beta_i)_i$.
--
--   For a projective state $y$, evaluate the reflected formulas at
--   $(m,u,v,w)=(-y_0,y_1,y_2,y_3)$. Define
--   $$\chi(y)=(\phi,\log y_1,\log y_2,\log y_3),$$
--   $$\mathcal T_y\xi=\left(-h\xi_0+
--   \frac{y_2\xi_2}{n(-y_0+1,y_2)}+
--   \frac{y_3\xi_3}{n(-y_0-1,y_3)},
--   \frac{\xi_1}{y_1},\frac{\xi_2}{y_2},\frac{\xi_3}{y_3}\right).$$
--   Let $\mathcal A_y d=(\sum_i C_{0i}d_i,\sum_i C_{1i}d_i,
--   \sum_i C_{2i}d_i,0)$ and $W_\mu d=(d_1,\mu^2d_2)$, with the sup norm.
--   The original-time clock rate is $\Omega(y)=6\omega_-(y)/D(y)$.
--   For $Y=\Psi_{t_0}(y,t)$ and $\xi=d_y\Psi_{t_0}(y,t)v$, set
--   $$\mathcal P_{y,t_0,t}v=\xi-(\xi_3/Y_3-v_3/y_3)H(Y),\qquad
--   \mathcal D_{y,t_0,t}v=\mathcal T_Y(\mathcal P_{y,t_0,t}v).$$
--   Thus $\mathcal D$ is the logarithmic variation at fixed relative
--   growing-wall clock.
--
--   For entry amplitudes $u,p$, define the feedback budget
--   $$\Lambda_\mu(u,p)=64\left(\frac{2u}{\mu^3}+\frac{p^2}{4\mu^3}\right)
--   +8192\left(\frac{4u}{\mu^2}+\frac{p^2}{16\mu^3}\right).$$
--
--   Let $a\leq b$, $\mu\geq4$, $D(y)>0$, and $q(a)=t_0$.
--   For every $z\in[a,b]$, suppose $q(z)\in I_{\max}(\Xi(y),t_0)$,
--   $1+(\alpha_{\Xi(y),t_0}(q(z)))_0>0$, and
--   $Y(z)=\Psi_{t_0}(y,q(z))\in\mathcal C_\mu$ with all three walls positive.
--   Assume $q'(z)=1/\Omega(Y(z))$, $y_1\leq y_2$,
--   $y_1\leq1/(10000\mu)$ and $y_3\leq1/10000$.
--   Write $\mathcal D_t=\mathcal D_{y,t_0,q(t)}$ and $\tau=t-a$.
--   For any $v=(v_0,0,0,0)$ and every $t\in[a,b]$,
--   $$|(\mathcal D_t v)_0|\leq\tfrac{16}{15}|v_0|,$$
--   $$|(\mathcal D_t v)_0-(\mathcal T_yv)_0|
--   \leq\tfrac{16}{15}\Lambda_\mu(y_1,y_2y_3)|v_0|,$$
--   $$\|W_\mu\mathcal D_tv\|_\infty\leq\tfrac{2048}{15}\tau|v_0|.$$
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Dynamics/ConnectionActualPhaseFeedback.lean#L9-L76

import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_42.hex_57.Def_BianchiIX_Algebra_Projective
import Definitions.hex_44.hex_84.Def_BianchiIX_Dynamics_ProjectiveState
import Definitions.hex_e0.hex_3d.Def_BianchiIX_Algebra_ConnectionBounds
import Definitions.hex_62.hex_95.Def_BianchiIX_Algebra_MatchingPhase
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_7c.hex_8a.Def_BianchiIX_Analysis_MatchingPhaseWeighted
import Definitions.hex_e7.hex_1f.Def_BianchiIX_Dynamics_Linearization
import Definitions.hex_3d.hex_c6.Def_BianchiIX_Analysis_ConnectionAmplitudeDifferential
import Definitions.hex_c4.hex_33.Def_BianchiIX_Analysis_MatchingKernelDifferential
import Definitions.hex_d8.hex_81.Def_BianchiIX_Analysis_MatchingKernelVariation
import Definitions.hex_5d.hex_7a.Def_BianchiIX_Analysis_ConnectionPhaseKernel
import Definitions.hex_69.hex_0f.Def_BianchiIX_Dynamics_ProjectiveOriginalTime
import Definitions.hex_d1.hex_9e.Def_BianchiIX_Analysis_MatchingPhaseWeightDifferential
import Definitions.hex_86.hex_d4.Def_BianchiIX_Dynamics_FlowDifferential
import Definitions.hex_50.hex_52.Def_BianchiIX_Analysis_MatchingPhaseWallDifferential
import Definitions.hex_0b.hex_06.Def_BianchiIX_Analysis_ConnectionPhaseNumerator
import Definitions.hex_c2.hex_b6.Def_BianchiIX_Dynamics_ProjectiveFlowVariation
import Definitions.hex_53.hex_d4.Def_BianchiIX_Analysis_ConnectionPhaseLinearization
import Definitions.hex_1f.hex_67.Def_BianchiIX_Dynamics_ConnectionClock
import Definitions.hex_7c.hex_23.Def_BianchiIX_Dynamics_ConnectionClockDifferential
import Definitions.hex_e5.hex_06.Def_BianchiIX_Dynamics_ConnectionFlowVariation
import Definitions.hex_54.hex_ac.Def_BianchiIX_Analysis_ConnectionCoefficientMatrix
import Definitions.hex_d3.hex_9b.Def_BianchiIX_Analysis_ConnectionLogCoordinates
import Definitions.hex_22.hex_9f.Def_BianchiIX_Analysis_ConnectionLogLinearization
import Definitions.hex_f1.hex_a6.Def_BianchiIX_Analysis_ConnectionWeightedVariation
import Definitions.hex_34.hex_ab.Def_BianchiIX_Analysis_ConnectionFeedbackBounds
import Definitions.hex_03.hex_a1.Def_BianchiIX_Dynamics_ConnectionLogFlowVariation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open BianchiIX
open Set

theorem BianchiIX.connectionLog_actual_radial_variation_bounds {y : ProjectiveState} {q : ℝ → ℝ}
    {t₀ μ a b : ℝ} (hab : a ≤ b) (hμ : 4 ≤ μ) (hden : 0 < projectiveStateDenom y)
    (hdom : ∀ z ∈ Icc a b, q z ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hchart : ∀ z ∈ Icc a b, 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ (q z) 0)
    (hm : ∀ z ∈ Icc a b, |-projectiveOriginalFlow y t₀ (q z) 0 - μ| ≤ 1 / 2)
    (hu : ∀ z ∈ Icc a b, 0 < projectiveOriginalFlow y t₀ (q z) 1 ∧
      projectiveOriginalFlow y t₀ (q z) 1 ≤ 1 / 10000)
    (hv : ∀ z ∈ Icc a b, 0 < projectiveOriginalFlow y t₀ (q z) 2 ∧
      projectiveOriginalFlow y t₀ (q z) 2 ≤ 1)
    (hw : ∀ z ∈ Icc a b, 0 < projectiveOriginalFlow y t₀ (q z) 3 ∧
      projectiveOriginalFlow y t₀ (q z) 3 ≤ 1)
    (hentry : y 1 ≤ y 2) (hsmall : y 1 ≤ (1 / 10000) / μ) (hwall : y 3 ≤ 1 / 10000)
    (hq : ∀ z ∈ Icc a b,
      HasDerivAt q (1 / connectionOriginalClockRate (projectiveOriginalFlow y t₀ (q z))) z)
    (hqa : q a = t₀) (v : ProjectiveState) (hv1 : v 1 = 0) (hv2 : v 2 = 0) (hv3 : v 3 = 0) :
    ∀ t ∈ Icc a b, |connectionLogFlowVariation y t₀ (q t) v 0| ≤ (16 / 15) * |v 0| ∧
      |connectionLogFlowVariation y t₀ (q t) v 0 - connectionLogTangent y v 0| ≤
        (16 / 15) * connectionPhaseFeedbackBudget μ (y 1) (y 2 * y 3) * |v 0| ∧
      ‖connectionWeightedTangent μ (connectionLogFlowVariation y t₀ (q t) v)‖ ≤
        (2048 / 15) * (t - a) * |v 0| := by sorry
